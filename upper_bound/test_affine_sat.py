import unittest, random
from itertools import product
from affine_sat import solve

def valid(a,cs): return all(any(a[abs(x)-1] == (x>0) for x in c) for c in cs)

def xor_clause(v,b):
    return [tuple(-i if a else i for i,a in zip(v,bits)) for bits in product((0,1),repeat=len(v)) if sum(bits)%2 != b]

class Tests(unittest.TestCase):
    def test_random(self):
        rng=random.Random(71)
        for n in range(1,8):
            for _ in range(200):
                cs=[tuple(rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randrange(5))) for _ in range(rng.randrange(15))]
                a,_=solve(n,cs)
                self.assertEqual(a is not None,any(valid(b,cs) for b in product((False,True),repeat=n)))
                if a is not None: self.assertTrue(valid(a,cs))
    def test_parity(self):
        for n in (4,8,16,32,64):
            cs=sum((xor_clause((i,i+1,i+2),i%2) for i in range(1,n-1)),[])
            a,s=solve(n,cs); self.assertTrue(valid(a,cs)); self.assertEqual(s['nodes'],1)
    def test_unsat_parity(self):
        cs=xor_clause((1,2),0)+xor_clause((2,3),0)+xor_clause((1,3),1)
        a,s=solve(3,cs); self.assertIsNone(a); self.assertEqual(s['nodes'],1)
    def test_empty(self):
        self.assertEqual(solve(0,[])[0],()); self.assertIsNone(solve(0,[()])[0])
if __name__=='__main__': unittest.main()
