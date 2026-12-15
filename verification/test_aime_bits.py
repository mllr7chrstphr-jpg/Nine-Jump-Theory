import random
import unittest
from aime_bits import check_pack, check_le32

class BitTests(unittest.TestCase):
    def test_header_layout(self):
        self.assertTrue(check_le32([[8,0],[8,8],[8,16],[8,24]]))
        for fields in (
            [[8,0],[8,7],[8,16],[8,24]],
            [[8,0],[8,8],[8,16],[8,25]],
            [[8,24],[8,16],[8,8],[8,0]],
            [[8,0],[8,8],[8,16]],
        ):
            self.assertFalse(check_le32(fields))
        rng=random.Random(194)
        for _ in range(10000):
            a,b,c,d=[rng.randrange(256) for j in range(4)]
            self.assertEqual(a|(b<<8)|(c<<16)|(d<<24), a+256*b+65536*c+16777216*d)
    def test_small_exhaustive(self):
        accepted=0
        for wa in range(1,5):
            for wb in range(1,5):
                for sa in range(8):
                    for sb in range(8):
                        ok=check_pack(8,[[wa,sa],[wb,sb]])
                        expected=sa+wa<=8 and sb+wb<=8 and (sa+wa<=sb or sb+wb<=sa)
                        self.assertEqual(ok,expected)
                        if ok:
                            accepted+=1
                            for a in range(1<<wa):
                                for b in range(1<<wb):
                                    x,y=a<<sa,b<<sb
                                    self.assertEqual(x|y,x+y)
                                    self.assertLess(x+y,256)
        self.assertGreater(accepted,0)
    def test_malformed(self):
        for bits,fields in [(0,[[1,0]]),(True,[[1,0]]),(32,[]),(32,[[0,0]]),
            (32,[[8,-1]]),(32,[[8,25]]),(32,[[8,0],[8,0]]),(32,[[True,0]]),
            (32,[[8,0.0]]),(32,[[8]])]:
            self.assertFalse(check_pack(bits,fields))
if __name__=="__main__": unittest.main()
