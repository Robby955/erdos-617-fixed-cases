"""Check the exact arithmetic and catch drift between generated specializations."""
from contextlib import redirect_stdout
from dataclasses import replace
from fractions import Fraction
import io
from pathlib import Path
import re
import unittest

from verify import cases, check, verify


class TestCutoff(unittest.TestCase):
    def test_all_cases(self):
        with redirect_stdout(io.StringIO()):
            verify(cases)

    def test_deficit_coverage(self):
        # Omission either exhausts coverage or invalidates a later residual estimate.
        for i in range(len(cases)):
            with self.subTest(i=i), redirect_stdout(io.StringIO()), self.assertRaises(AssertionError):
                verify(cases[:i] + cases[i+1:])

    def test_threshold_boundaries(self):
        # Abstract deficits in units of 1/r, with unlisted entries zero.
        # Realizability by a graph is not required for the selector.
        r=cases[0][1].cutoff
        # Use a multiple of 10^6 for exact equality at every rational boundary.
        r=((r+999999)//1000000)*1000000
        prior=[]
        remaining=Fraction(1)
        for j,(n,p) in enumerate(cases):
            t=p.a*r
            self.assertEqual(t.denominator,1)
            copies,rest=divmod(r-1-sum(prior),int(t))
            self.assertGreater(copies,0)
            deficits=prior+[int(t)]*copies+[rest]
            self.assertLessEqual(len(deficits),r)
            self.assertEqual(sum(deficits),r-1)
            first=next(k for k,(m,q) in enumerate(cases)
                       if sum(d>q.a*r for d in deficits)<=m)
            self.assertEqual(first,j)
            light=sum(d for d in deficits if d<=t)
            self.assertEqual(Fraction(light,r),remaining-Fraction(len(prior)+1,r))
            block=n+1-len(prior)
            self.assertGreater(block,0)
            prior.extend([int(t)+1]*block)
            remaining-=block*p.a
        self.assertGreater(sum(prior),r)

    def test_blocking_credit(self):
        for _,p in cases:
            allowance=p.light-p.credit-Fraction(1,10**6)
            self.assertTrue(0<allowance<p.split)
            self.assertLessEqual(allowance+Fraction(1,p.cutoff),p.light-p.credit)
            for credits in ([], [0], [allowance], [allowance/2]*3,
                            [2*allowance,3*allowance], [p.split]):
                self.assertLessEqual(sum(max(0,c-allowance) for c in credits),
                                     max(0,sum(credits)-allowance))

    def test_arithmetic(self):
        rem,prev=Fraction(1),-1
        for n,p in cases:
            for field, value in (("k",p.k-1), ("mu",p.mu-Fraction(1,100000)),
                                 ("L1",p.L1-Fraction(1,100000)), ("X",Fraction(0)),
                                 ("cutoff",2880000)):
                with self.subTest(n=n,field=field), redirect_stdout(io.StringIO()), self.assertRaises(AssertionError):
                    check(replace(p, **{field:value}),n,rem)
            rem-=(n-prev)*p.a
            prev=n

    def test_residual(self):
        for n,p in cases[1:]:
            with self.subTest(n=n), redirect_stdout(io.StringIO()), self.assertRaises(AssertionError):
                check(p,n,Fraction(1))

    def test_uniform_sources(self):
        src = Path(__file__).parent / 'Cutoff298'
        def skeleton(path):
            s = re.sub(r'Case[A-L]', 'Branch', path.read_text())
            return re.sub(r'(?<!\w)\d+(?:\.\d+)?', '#', s)
        template = {p.name[5:]:skeleton(p) for p in src.glob('CaseA*.lean')}
        self.assertEqual(len(template),33)
        for case in "BCDEFGHIJKL":
            other = {p.name[5:]:skeleton(p) for p in src.glob(f'Case{case}*.lean')}
            self.assertEqual(template.keys(),other.keys())
            for stem in template:
                with self.subTest(case=case, module=stem):
                    self.assertEqual(template[stem],other[stem])

    def test_branch_constants(self):
        src = Path(__file__).parent / 'Cutoff298'
        selector = (src/'Selector.lean').read_text()
        for case,(n,p) in zip("ABCDEFGHIJKL",cases,strict=True):
            numeric = (src/f'Case{case}Numeric.lean').read_text()
            a = re.search(r'def a : ℝ := (\S+)',numeric)[1]
            self.assertEqual(Fraction(a),p.a)
            self.assertIn(f'({p.k+1}+h)^2/{p.cutoff}',numeric)
            self.assertIn(f'(P.filter fun i => {a} < b i).card ≤ {n}',selector)
            self.assertIn(f'H.card ≤ {p.k}',(src/f'Case{case}Mark.lean').read_text())


    def test_written_tables(self):
        # Every displayed decimal and count in each of the five tables.
        note = (Path(__file__).parent/'PROOF.md').read_text()
        self.assertIn(r'E_j=\rho_0(K+1+j)^2',note)
        self.assertIn(r'\frac{200057}{200000}',note)
        rows = [line.strip('|').split('|') for line in note.splitlines()
                if re.match(r'^\| [A-L] \|',line)]
        self.assertEqual(len(rows),84)
        rem,prev=Fraction(1),-1
        for letter,(n,p) in zip('ABCDEFGHIJKL',cases,strict=True):
            expected = [[p.a,n,p.m,p.k,p.h,p.w,p.pad,p.V,p.g,rem]]
            rem-=(n-prev)*p.a
            prev=n
            for j,(T,Q,M,L) in enumerate(p.rows):
                expected.append([j,j*p.light,T,[0,p.L1,p.L2][j],Q,M,L])
            expected.extend([[p.rad,p.low,p.high,p.mu,p.plus,p.minus,p.X],
                             [p.G1,p.G2,p.Gh,p.O1,p.O2],
                             [p.light,p.credit,p.split,p.charge,p.heavy,p.limit]])
            actual = [[Fraction(x.strip()) for x in r[1:]] for r in rows if r[0].strip()==letter]
            self.assertEqual(expected,actual)

    def test_solution_is_separate(self):
        root=Path(__file__).parent
        for file in [root/'Solution.lean',*(root/'Cutoff298').glob('*.lean')]:
            s=file.read_text()
            self.assertTrue(s.startswith('module\n'),file)
            self.assertLessEqual(len(s.splitlines()),10000)
            self.assertNotRegex(s,r'\b(sorry|sorryAx|axiom|admit|native_decide|unsafe|implemented_by|ofReduceBool)\b')
            self.assertNotIn('import Challenge',s)
        challenge=(root/'Challenge.lean').read_text()
        self.assertEqual(challenge.count('by sorry'),2)
        self.assertTrue(all(line.startswith('public import Mathlib.') for line in
                            challenge.splitlines() if 'import ' in line))

if __name__ == '__main__':
    unittest.main()
