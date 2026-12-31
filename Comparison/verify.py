"""Check Theorem C against prepared Lean imports. Python 3.10+ and the standard library.
SPDX-License-Identifier: Apache-2.0
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import time

ROOT = Path(__file__).resolve().parent
BASE = 'wp-grand-riemann-hypothesis'
R2 = BASE + '.R1.H1.R2'
TARGET = 'OMA.R_wp_grand_riemann_hypothesis_R1_H1_R2.H2'
OMA_REV = '9aa97e742ec3df52bce6723c93deeb129c167399'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
PINS = {
    BASE: '490ce8815a9ee7a7255918bdec644ffb4a5530d1251277a60c563940af54fd87',
    BASE + '.R1': '1e68832325a3469fbdb780fcf53ad1e80b040ec21a89027b6b9d523c56f77498',
    R2: '50dbb65f8527e9394cd27e68a749d7c2dc54c066a77d02fcfea6a883a3b436b2',
}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
EXPECTED = {TARGET, 'EulerSections.theorem_A', 'EulerSections.OMAH2Sections',
            'EulerSections.oma_h2_iff', 'H2SectionsCheck.originalStatement',
            'H2SectionsCheck.polynomialStatement', 'H2SectionsCheck.cutoff',
            'H2SectionsCheck.positiveThreshold'}
FLAGS = ['-j1', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false']


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(src, dst):
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src, dst)
    require(digest(dst) == digest(src), 'Copy mismatch for ' + src.name)


def memory_check(log):
    if os.name != 'nt':
        return
    query = r"""
$ErrorActionPreference = 'Stop'
$m = Get-CimInstance -ClassName Win32_PerfFormattedData_PerfOS_Memory
$n = @(Get-Process -Name lean -ErrorAction SilentlyContinue).Count
[PSCustomObject]@{
  freeMiB = [Math]::Floor(($m.CommitLimit - $m.CommittedBytes) / 1MB)
  otherLean = $n
} | ConvertTo-Json -Compress
"""
    result = json.loads(subprocess.check_output(
        ['powershell.exe', '-NoProfile', '-NonInteractive', '-Command', query],
        creationflags=subprocess.CREATE_NO_WINDOW, timeout=30))
    log('Windows commit headroom (MiB)', result['freeMiB'], 'other Lean processes', result['otherLean'])
    require(result['freeMiB'] >= 10240 and result['otherLean'] <= 1,
            'No Lean process started. Retry when there is sufficient free memory.')


def compare_sources(args, log):
    log('OMA source reference', OMA_REV)
    for problem, pin in PINS.items():
        folder, prefix = (('statements', 'OMAStatements/S_') if problem == BASE
                          else ('reductions', 'OMAReductions/R_'))
        path = folder + '/' + problem + '.lean'
        module = prefix + re.sub('[^a-zA-Z0-9]', '_', problem)
        require(digest(args.oma / path) == digest(args.fc / (module + '.lean')) == pin,
                'OMA and prepared FC sources must match the pinned bytes for ' + path)
        log('SHA-256 OMA and FC', path, pin)
        obj = module + '.olean'
        stage(args.fc_lib / obj, args.out / obj)
        log('SHA-256 import', obj, digest(args.out / obj))
    for name in ('H2Sections.lean', 'Receipt.lean'):
        stage(ROOT / name, args.out / name)
        log('SHA-256', name, digest(args.out / name))

    source = (args.oma / 'reductions' / (R2 + '.lean')).read_text(encoding='utf-8')
    full = source.split('def H2 : Prop :=\n', 1)[1].split('\ndef H3 : Prop :=', 1)[0].rstrip()
    premises = full.split('      Exists fun H : Complex -> Complex =>', 1)[0]
    proof = (args.out / 'H2Sections.lean').read_text(encoding='utf-8')
    check = (args.out / 'Receipt.lean').read_text(encoding='utf-8')
    require(full in check and check.count(premises) == 2, 'The reference expressions changed')
    require(proof.split('def OMAH2Sections (d : ℕ) : Prop :=\n', 1)[1].startswith(premises),
            'The premise list changed')
    require(not re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by)\b', proof + check),
            'Unexpected declaration or placeholder in comparison files')
    log('PASS. Full reference expression and both copies of the original premise list match.')


def verify(args, log):
    log('Theorem C. Offline comparison with', TARGET)
    log('Python', platform.python_version(), platform.system(), 'LEAN_NUM_THREADS=1')
    require((args.fc / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.33.1',
            'Unexpected Lean toolchain')
    packages = json.loads((args.fc / 'lake-manifest.json').read_text(encoding='utf-8'))['packages']
    require([p['rev'] for p in packages if p['name'] == 'mathlib'] == [MATHLIB], 'Unexpected Mathlib pin')
    log('Mathlib revision in the FC manifest', MATHLIB)

    roots = [args.out]
    paths = args.lean_path_file.read_text(encoding='utf-8-sig').strip()
    for entry in args.lib + [Path(s) for s in paths.split(os.pathsep) if s]:
        folder = entry.resolve()
        if folder == args.fc_lib or not folder.is_dir():
            continue
        require(not any((folder / key).exists() for key in ('OMAReductions', 'OMAStatements')),
                'Exclude other OMA modules from the dependency search path')
        if folder not in roots:
            roots.append(folder)
    obj = next((p / 'NumberFieldTest.olean' for p in roots if (p / 'NumberFieldTest.olean').is_file()), None)
    require(obj is not None, 'Supply the prepared NumberFieldTest library')
    log('SHA-256 input NumberFieldTest.lean', digest(args.euler_source))
    log('SHA-256 import NumberFieldTest.olean', digest(obj))
    compare_sources(args, log)
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str, roots)),
               PATH=str(args.lean.parent) + os.pathsep + os.environ['PATH'])

    def lean(*options):
        memory_check(log)
        log('$ lean', *options)
        start = time.monotonic()
        result = subprocess.run([args.lean, *options], cwd=args.out, env=env, stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=1800)
        output = result.stdout.decode('utf-8', 'replace').strip()
        if output:
            log(output)
        log('Exit code', result.returncode, 'elapsed seconds', round(time.monotonic() - start, 2))
        result.check_returncode()
        return output

    require('version 4.33.1,' in lean('-j1', '--version'), 'Wrong compiler version')
    require(not lean(*FLAGS, '-o', 'H2Sections.olean', 'H2Sections.lean'), 'Unexpected diagnostics')
    output = lean(*FLAGS, 'Receipt.lean')
    reports = {}
    for line in output.splitlines():
        match = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", line)
        if match:
            name, axioms = match.groups()
            require(name not in reports, 'Duplicate axiom report for ' + name)
            reports[name] = set(filter(None, (axioms or '').split(', ')))
    require(reports.keys() == EXPECTED, 'Unexpected or missing axiom reports')
    require(all(v <= ALLOWED for v in reports.values()), 'Unexpected axiom dependency')
    require('warning:' not in output and 'error:' not in output, 'Unexpected diagnostics')
    log('PASS. Theorem C, original H2, expanded polynomial test, cutoff, threshold and eight axiom reports.')
    log('This checks the equivalence. The two equivalent assertions remain open.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('lean', 'oma', 'fc', 'euler-source', 'lean-path-file', 'out'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--fc-lib', type=Path, help='Compiled OMA import root in the prepared FC project')
    parser.add_argument('--lib', type=Path, action='append', default=[],
                        help='Additional compiled library root, repeatable')
    args = parser.parse_args()
    args.lean = args.lean.resolve()
    args.out = args.out.resolve()
    args.fc_lib = (args.fc_lib or args.fc / '.lake/build/lib/lean').resolve()
    require(args.lean.is_file(), 'Supply a local compiler executable')
    for origin in (args.fc, args.fc_lib, args.oma):
        require(not args.out.is_relative_to(origin.resolve()), 'Keep output outside the prepared projects')
    args.out.mkdir(parents=True, exist_ok=False)
    with (args.out / 'Verification.txt').open('x', encoding='utf-8', newline='\n') as stream:
        def log(*parts):
            print(*parts, file=stream, flush=True)
            print(*parts, flush=True)
        verify(args, log)


if __name__ == '__main__':
    main()
