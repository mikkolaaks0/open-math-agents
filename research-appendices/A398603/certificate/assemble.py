from pathlib import Path

root = Path(__file__).parent
sources = ['AxisCheck', 'AxisData', 'AxisBlocks', 'AxisSound', 'AxisProof', 'Final']
proof = 'import OMAReductions.R_oeis_a398603_R1_H1_R2_H2_R1\n\n'
for source in sources:
    lines = (root / f'{source}.lean').read_text(encoding='utf-8').splitlines()
    body = '\n'.join(line for line in lines if not line.startswith('import ')).strip()
    proof += body + '\n\n'
out = root / 'proofs' / 'oeis-a398603.R1.H1.R2.H2.R1.H1.lean'
out.parent.mkdir(exist_ok=True)
out.write_bytes(proof.rstrip().encode('utf-8') + b'\n')
print(out, out.stat().st_size)
