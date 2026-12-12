"""gen_lean.py (D3 step 30, 12 Dec 2026): Lean 4 (core only, no imports) files for family RX (rational g.f. names, no
b-file). One file per entry, statement checked by `decide +kernel` (standard axioms; no native_decide):
  * num, den = the ASTs of the OEIS name 'Expansion of num/den' (literal transcription; Lean expands them itself);
  * C = coefficients 0..M-1 (the new b-file terms a(off)..), D = the OEIS DATA, s = shift (D = C[s : s+|D|]);
  * theorem: den(0) != 0, den * C == num (mod x^M) coefficient by coefficient, |C| = M, and the DATA match.
Since den(0) != 0, den*C == num mod x^M determines C uniquely: C is exactly the first M coefficients of num/den.
Red control per entry: the same file with the LAST term + 1 (must fail to build).
usage: gen_lean.py outA.jsonl outB.txt dir [limit]"""
import sys, json, os
src, bfile, d = sys.argv[1:4]; LIM = int(sys.argv[4]) if len(sys.argv) > 4 else 10**9
agree = {l.split()[0] for l in open(bfile) if ' AGREE ' in l}
PRE = '''set_option maxRecDepth 100000
namespace QVRX
inductive E where
  | x : E
  | c : Int → E
  | neg : E → E
  | add : E → E → E
  | sub : E → E → E
  | mul : E → E → E
  | pow : E → Nat → E
def padd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q
def pmul : List Int → List Int → List Int
  | [], _ => []
  | a :: p, q => padd (q.map (a * ·)) (0 :: pmul p q)
def ppow (p : List Int) : Nat → List Int
  | 0 => [1]
  | k + 1 => pmul p (ppow p k)
/-- the polynomial (coefficient list, x^0 first) denoted by an expression -/
def ev : E → List Int
  | .x => [0, 1]
  | .c a => [a]
  | .neg a => (ev a).map (fun t => -t)
  | .add a b => padd (ev a) (ev b)
  | .sub a b => padd (ev a) ((ev b).map (fun t => -t))
  | .mul a b => pmul (ev a) (ev b)
  | .pow a k => ppow (ev a) k
def dot : List Int → List Int → Int
  | a :: as, b :: bs => a * b + dot as bs
  | _, _ => 0
/-- chk q dq p w C: for every n < |C|, Σ_k q_k C_(n-k) = p_n (w = C_(n-1), C_(n-2), ... reversed window) -/
def chk (q : List Int) (dq : Nat) : List Int → List Int → List Int → Bool
  | _, _, [] => true
  | p, w, a :: as => (dot q (a :: w) == p.headD 0) && chk q dq p.tail ((a :: w).take dq) as
end QVRX
open QVRX
'''
def ast(e):
    k = e[0]
    if k == 'x': return '.x'
    if k == 'c': return f'(.c {e[1]})'
    if k == 'neg': return f'(.neg {ast(e[1])})'
    if k == 'pow': return f'(.pow {ast(e[1])} {e[2]})'
    return f'(.{k} {ast(e[1])} {ast(e[2])})'
def lst(v): return '[' + ', '.join(map(str, v)) + ']'
os.makedirs(os.path.join(d, 'main'), exist_ok=True); os.makedirs(os.path.join(d, 'red'), exist_ok=True)
n = 0
for line in open(src):
    j = json.loads(line)
    if not j.get('ok') or j['A'] not in agree: continue
    if n >= LIM: break
    A = j['A']; C = j['coeffs']; M = len(C); s = j['shift']; D = j['data']
    for kind, CC in (('main', C), ('red', C[:-1] + [C[-1] + 1])):
        body = (f"/-! {A} (OEIS, CC BY-SA 4.0, https://oeis.org/{A}): name 'Expansion of {j['expr']}'.\n"
                f"New terms: a(n) = coefficient of x^(n - {j['off'] - s}) for n = {j['off']}..{j['off'] + M - s - 1} "
                f"({M - s} terms; OEIS DATA has {len(D)}). {'RED CONTROL: last term + 1, must FAIL.' if kind == 'red' else ''} -/\n"
                f"def num_{A} : E := {ast(j['ast'][0])}\ndef den_{A} : E := {ast(j['ast'][1])}\n"
                f"def C_{A} : List Int := {lst(CC)}\ndef D_{A} : List Int := {lst(D)}\n"
                f"theorem RX_{A} : (ev den_{A}).headD 0 ≠ 0 ∧ chk (ev den_{A}) ((ev den_{A}).length - 1) (ev num_{A}) [] C_{A} = true ∧\n"
                f"    C_{A}.length = {M} ∧ (C_{A}.drop {s}).take {len(D)} = D_{A} := by decide +kernel\n#print axioms RX_{A}\n")
        open(os.path.join(d, kind, f'RX_{A}.lean'), 'w').write(PRE + body)
    n += 1
print('gen_lean wrote', n, 'entries (main + red)')
