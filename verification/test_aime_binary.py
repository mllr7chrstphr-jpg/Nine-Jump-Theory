import ctypes
import hashlib
import random
import struct
import subprocess
import tempfile
import unittest
from pathlib import Path
from aime_binary import decode

ROOT=Path(__file__).resolve().parent
def encode(tokens):
    return struct.pack("<I",len(tokens))+b"".join(struct.pack("<II",len(p),k)+p for p,k in tokens)

class BinaryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.temp=tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.temp.cleanup)
        lib=Path(cls.temp.name)/"core63.so"
        # Freeze the original decoder and its two arithmetic helpers.
        for name,digest in {
          "core63.c":"badd51a21259fe53f692fab9f28351440f0c1f1670c5b0f29d41280468e1a072",
          "core63.h":"a2bf2d97c8741206a433d24784397f25be788ca04d18448da29638fefe805f24",
          "copy62.h":"ac2658284ee550f524657d68d4b21960b974db60ca919a080ff20aa098da8938",
          "token62.h":"f2de70058a76dcf9fafd4b456ee8ac73579217805c0f226ebf069e06dafb1462",
        }.items():
            if hashlib.sha256((ROOT/name).read_bytes()).hexdigest()!=digest:
                raise RuntimeError("frozen source changed: "+name)
        subprocess.run(["cc","-std=c11","-O2","-Wall","-Wextra","-Werror","-shared","-fPIC",str(ROOT/"core63.c"),"-o",str(lib)],check=True)
        cls.lib=ctypes.CDLL(str(lib))
        cls.fn=cls.lib.aim_core63_decode
        cls.fn.argtypes=[ctypes.c_void_p,ctypes.c_size_t,ctypes.c_void_p,ctypes.c_size_t]
        cls.fn.restype=ctypes.c_int
    def compare(self,data,expected):
        old=bytes([0xa5])*expected
        want_status,want=decode(data,expected,old)
        src=ctypes.create_string_buffer(data)
        guard=16
        out=ctypes.create_string_buffer(b"Q"*guard+old+b"R"*guard)
        status=self.fn(ctypes.addressof(src),len(data),ctypes.addressof(out)+guard,expected)
        self.assertEqual(status,want_status)
        self.assertEqual(out.raw[guard:guard+expected],want)
        self.assertEqual(out.raw[:guard],b"Q"*guard)
        self.assertEqual(out.raw[guard+expected:guard+expected+guard],b"R"*guard)
        self.assertEqual(src.raw[:len(data)],data)
        return status
    def test_differential(self):
        rng=random.Random(195)
        valid=invalid=mutated_valid=0
        for _ in range(1000):
            tokens=[(rng.randbytes(rng.randint(1,16)),rng.randint(1,16)) for _ in range(rng.randint(0,8))]
            data=encode(tokens);expected=sum(len(p)*k for p,k in tokens)
            self.assertEqual(self.compare(data,expected),0);valid+=1
            for bad,e in [(data[:-1],expected),(data+b"X",expected),(data,expected+1)]:
                self.assertEqual(self.compare(bad,e),1);invalid+=1
            changed=bytearray(data)
            changed[rng.randrange(len(changed))]^=1<<rng.randrange(8)
            if self.compare(bytes(changed),expected):invalid+=1
            else:mutated_valid+=1
        print(f"binary_differential_valid={valid} rejected={invalid} mutated_valid={mutated_valid}")
    def test_extreme_headers(self):
        for w,k in [(0,1),(1,0),(0xffffffff,0xffffffff),(1,0xffffffff)]:
            self.assertEqual(self.compare(struct.pack("<III",1,w,k)+b"x",1),1)
        self.assertEqual(self.compare(encode([(b"x",1),(b"y",0)]),1),1)
if __name__=="__main__":unittest.main()
