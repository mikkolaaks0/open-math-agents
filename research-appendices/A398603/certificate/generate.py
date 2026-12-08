from math import gcd, isqrt
from pathlib import Path

root = Path(__file__).parent
prime = lambda n: n > 1 and all(n % d for d in range(2, isqrt(n) + 1))
primes = [q for q in range(19, 308, 4) if prime(q)]
qs = [(q, sum(pow(i, -1, q) << (9*i) for i in range(1, q))) for q in primes]
qs_literal = '[' + ','.join(f'({q},0x{v:x})' for q, v in qs) + ']'
maximum = 5774
represent = [0] * (maximum+1)
for m in range(2, isqrt(maximum)+1):
    for n in range(1, m):
        hyp = m*m + n*n
        if hyp > maximum:
            break
        if (m-n) % 2 and gcd(m, n) == 1:
            for mult in range(1, maximum//hyp+1):
                x, y = mult*(m*m-n*n), mult*2*m*n
                represent[mult*hyp] = x + 8192*y
data = sum(w << (26*t) for t, w in enumerate(represent))
table = 'import AxisCheck\n\nnamespace AxisCertificate\n\n'
table += f'def moduli : List (Nat × Nat) := {qs_literal}\n\n'
table += f'def witnesses : Nat := 0x{data:x}\n\n'
table += 'def witness (t : Nat) : Nat := (witnesses >>> (26*t)) % 67108864\n\n'
table += 'def checked (t : Nat) := checkRow t (witness t) moduli\n\n'
table += 'end AxisCertificate\n'
(root/'AxisData.lean').write_text(table,encoding='utf-8')
bench = 'import AxisData\n\nopen AxisCertificate\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
bench += 'example : (List.range 32).all checked = true := by decide +kernel\n'
(root/'Bench.lean').write_text(bench,encoding='utf-8')
cert = 'import AxisData\n\nnamespace AxisCertificate\n\n'
cert += 'def checkBlock (b : Nat) : Bool := (List.range 64).all fun i =>\n'
cert += '  let t := 64*b+i\n  5774 < t || checked t\n\n'
cert += 'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n'
cert += 'theorem allBlocks : (b : Nat) → b < 91 → checkBlock b = true\n'
for b in range(91):
    cert += f'  | {b}, _ => by decide +kernel\n'
cert += '  | n+91, h => by omega\n\nend AxisCertificate\n'
(root/'AxisBlocks.lean').write_text(cert, encoding='utf-8')
print('moduli',primes,'active rows',sum(gcd(t,462)==1 and not represent[t] for t in range(maximum+1)))
