"""Portable smoke tests for already-public reference arithmetic and core63 C.
Standard library only, local compiler, no packages, network or secrets."""
import ctypes as C,hashlib,json,os,pathlib,platform,random,struct,subprocess,sys,tempfile

def run(root):
 root=pathlib.Path(root).resolve();sys.path.insert(0,str(root/'experiments/reference_arithmetic'));from reference_arithmetic import multiply
 r=random.Random(2809);arith=0;valid=0;invalid=0
 for a in range(128):
  for b in range(128):
   if multiply(a,b)!=a*b:raise RuntimeError('arithmetic mismatch')
   arith+=1
 for n in (64,256,1024,8192,32768):
  for j in range(64):
   for a,b in [((1<<n)-r.randrange(1,2**31),(1<<n)+r.randrange(1,2**31)),(r.getrandbits(n),r.getrandbits(n))]:
    if multiply(a,b)!=a*b:raise RuntimeError('arithmetic mismatch')
    arith+=1
 with tempfile.TemporaryDirectory() as d:
  mac=platform.system()=='Darwin';lib=pathlib.Path(d)/('core.dylib' if mac else 'core.so');src=root/'verification/core63.c'
  subprocess.run([os.environ.get('CC','cc'),'-O2','-std=c11','-dynamiclib' if mac else '-shared','-fPIC',str(src),'-o',str(lib)],check=True)
  f=C.CDLL(str(lib)).aim_core63_decode;f.argtypes=[C.c_void_p,C.c_size_t,C.c_void_p,C.c_size_t];f.restype=C.c_int
  for _ in range(1000):
   tokens=[(r.randbytes(r.randrange(1,33)),r.randrange(1,40)) for _ in range(r.randrange(8))];raw=b''.join(b*k for b,k in tokens);wire=struct.pack('<I',len(tokens))+b''.join(struct.pack('<II',len(b),k)+b for b,k in tokens)
   out=C.create_string_buffer(max(1,len(raw)))
   if f(wire,len(wire),out,len(raw)) or out.raw[:len(raw)]!=raw:raise RuntimeError('decoder mismatch')
   valid+=1
   for bad in (wire[:-1],wire+b'x'):
    out=C.create_string_buffer(b'\x5a'*max(1,len(raw)),max(1,len(raw)));before=out.raw
    if f(bad,len(bad),out,len(raw))!=1 or out.raw!=before:raise RuntimeError('invalid input accepted or output changed')
    invalid+=1
 report={'system':platform.system(),'machine':platform.machine(),'platform':platform.platform(),'compiler':subprocess.check_output([os.environ.get('CC','cc'),'--version'],text=True).splitlines()[0],'python':platform.python_version(),'arithmetic_checks':arith,'decoder_valid':valid,'decoder_rejected':invalid,'source_sha256':{str(x.relative_to(root)):hashlib.sha256(x.read_bytes()).hexdigest() for x in [root/'experiments/reference_arithmetic/reference_arithmetic.py',root/'verification/core63.c',root/'verification/core63.h',root/'verification/copy62.h',root/'verification/token62.h']},'scope':'Already-public Python reference arithmetic and native v63 C decoder only; not full a28 or independent replication'}
 print(json.dumps(report,indent=2));return report
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else pathlib.Path(__file__).resolve().parents[2])
