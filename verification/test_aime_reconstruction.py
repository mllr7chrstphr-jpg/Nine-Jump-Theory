"""Concrete functional reconstruction tests for an abstract byte buffer.
Not a proof of compiled C semantics.
"""
import random
import unittest

def reconstruct(pattern,count):
    if type(pattern) is not bytes or not pattern or type(count) is not int or count<1:
        raise ValueError("invalid token")
    w=len(pattern); total=w*count
    if total>1048576:raise ValueError("test allocation limit")
    buf=bytearray(total)
    buf[:w]=pattern
    filled=w
    steps=0
    while filled<total:
        step=min(filled,total-filled)
        assert 0<step<=filled and filled+step<=total
        assert filled%w==0
        buf[filled:filled+step]=buf[:step]
        filled+=step
        steps+=1
        assert filled%w==0
    return bytes(buf),steps

class ReconstructionTests(unittest.TestCase):
    def test_exhaustive_small_patterns(self):
        import itertools
        cases=0
        for width in range(1,5):
            for digits in itertools.product(range(3),repeat=width):
                pattern=bytes(digits)
                for count in range(1,17):
                    result,steps=reconstruct(pattern,count)
                    self.assertEqual(result,pattern*count)
                    self.assertEqual(steps,(count-1).bit_length())
                    cases+=1
        print(f"reconstruction_exhaustive_cases={cases}")
    def test_random_patterns(self):
        rng=random.Random(194)
        for _ in range(2000):
            pattern=bytes(rng.randrange(256) for _ in range(rng.randint(1,64)))
            count=rng.randint(1,129)
            result,steps=reconstruct(pattern,count)
            self.assertEqual(result,pattern*count)
            self.assertEqual(steps,(count-1).bit_length())
    def test_corruption_controls(self):
        pattern=b"ABC"
        expected=pattern*5
        result,_=reconstruct(pattern,5)
        self.assertEqual(result,expected)
        for i in range(len(result)):
            bad=bytearray(result);bad[i]^=1
            self.assertNotEqual(bytes(bad),expected)
        for pattern,count in [(b"",1),(b"x",0),(b"x",-1),(b"x",True)]:
            with self.assertRaises(ValueError):reconstruct(pattern,count)
if __name__=="__main__":unittest.main()
