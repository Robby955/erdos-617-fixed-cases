"""Guard the numerical certificate against specific overstatements."""
import contextlib
from dataclasses import replace
from fractions import Fraction
import io
import unittest

import verify25


class CheckCutoff(unittest.TestCase):
    def check(self, inputs):
        with contextlib.redirect_stdout(io.StringIO()):
            verify25.check(inputs)

    def test_both_certificates(self):
        self.check(verify25.old)
        self.check(verify25.new)

    def test_insufficient_budgets(self):
        case = verify25.new
        for mistake in (
            dict(k=622),
            dict(g=Fraction(".00000346")),
            dict(L1=Fraction(".080")),
            dict(rows=(*case.rows[:2], verify25.row(".133 23.50 .1826 1.5825"))),
            dict(cutoff=24000000),
        ):
            with self.subTest(change=mistake), self.assertRaises(AssertionError):
                self.check(replace(case, **mistake))


if __name__ == "__main__":
    unittest.main()
