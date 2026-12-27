#!/usr/bin/env python3
"""Check that the copy of the formula is still the one that was copied. No writes."""
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
COPY = ROOT/'formal/EndogenousReproductionFormula.lean'
# Formula.lean of supermaxlol/endogenous-reproduction-formula, last changed there in this commit.
COMMIT = 'd841c00b96fa843f692241318d4295be280512f2'
SHA256 = '2cf92e14f260a43b4c6cf77be3c72d813eeb976f64164ee2d85c73e9290fef56'


def check():
    found = hashlib.sha256(COPY.read_bytes()).hexdigest()
    return {'passed': found == SHA256, 'commit': COMMIT, 'sha256': found}


if __name__ == '__main__':
    result = check()
    print(result)
    raise SystemExit(0 if result['passed'] else 1)
