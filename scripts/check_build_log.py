#!/usr/bin/env python3
"""Check a fresh `lake build` log against evidence/verification-manifest.json.

Every audited declaration in the manifest must appear in the log with an axiom set inside
{propext, Classical.choice, Quot.sound}; the log must contain no errors and no sorryAx.
Usage: python3 scripts/check_build_log.py build.log
"""
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
LINE = re.compile(r"^info: (\S+?):\d+:\d+: '(.*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", re.M)


def main(log_path):
    log = Path(log_path).read_text(errors='replace')
    manifest = json.loads((ROOT / 'evidence/verification-manifest.json').read_text())
    assert 'sorryAx' not in log, 'sorryAx in build log'
    errors = [l for l in log.splitlines() if l.startswith('error')]
    assert not errors, errors[:5]
    assert re.search(r'^Build completed successfully', log, re.M), 'build did not complete'
    seen = {}
    for m in LINE.finditer(log):
        path, name, axioms = m.group(1), m.group(2), m.group(3) or ''
        seen[(path, name)] = {a.strip() for a in axioms.split(',') if a.strip()}
    missing, bad, total = [], [], 0
    for module, info in manifest['modules'].items():
        for name in info['audited_declarations']:
            total += 1
            key = (info['source'], name)
            if key not in seen:
                missing.append(key)
            elif seen[key] - STANDARD:
                bad.append((key, sorted(seen[key])))
    assert not bad, ('non-standard axioms', bad[:5])
    assert not missing, (f'{len(missing)} audited declarations missing from the log', missing[:5])
    assert total == manifest['audited_endpoints'], (total, manifest['audited_endpoints'])
    print(f"PASS: fresh build, {manifest['module_count']} modules, {total} audited declarations, "
          'standard axioms only, no errors, no sorryAx.')


if __name__ == '__main__':
    main(sys.argv[1])
