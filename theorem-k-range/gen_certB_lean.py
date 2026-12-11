r"""Theorem K range, Lean statement of one S block (12 Dec 2026; second program besides the C certificate checker).
Reads only the S line and the Q1/Q2 line of the certificate; recomputes everything else independently (own Pratt trees
by trial division + Pollard-Brent, single primitive-root base per prime for Mathlib's lucas_primality; own coprime
splits n = a*b for every n in (Q1, Q2)). Writes CertB_s<s>.lean (Mathlib) proving
  Nat.Prime Q1 /\ Nat.Prime Q2 /\ q <= Q1 /\ rows_I(Q1) <= N_K /\ N_K < rows_I(Q2) /\ forall n, Q1 < n -> n < Q2 -> not IsPrimePow n
with rows_I(Q) = 2Q^3 - Q^2 - 2(Q - q), N_K = 3q^3 - 2, q = 4^s.   usage: gen_certB_lean.py CERT S [RED]"""
import sys, math, random, os
random.seed(20261212)
cert, S = sys.argv[1], int(sys.argv[2]); RED = len(sys.argv) > 3
blk = None; Q1 = Q2 = None
for l in open(cert):
    w = l.split()
    if not w: continue
    if w[0] == 'S': blk = int(w[1])
    elif w[0] == 'Q1' and blk == S: Q1, Q2 = int(w[1]), int(w[3])
assert Q1, 'no block'
q = 4 ** S; NK = 3 * q ** 3 - 2
def isprp(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d, r = n - 1, 0
    while d % 2 == 0: d //= 2; r += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def brent(n):
    if n % 2 == 0: return 2
    while True:
        y, c, m = random.randrange(1, n), random.randrange(1, n), 128; g = r = qq = 1
        while g == 1:
            x = y
            for _ in range(r): y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                for _ in range(min(m, r - k)): y = (y * y + c) % n; qq = qq * abs(x - y) % n
                g = math.gcd(qq, n); k += m
            r *= 2
        if g == n:
            g = 1
            while g == 1: ys = (ys * ys + c) % n; g = math.gcd(abs(x - ys), n)
        if g != n: return g
def factor(n, out):
    for p in range(2, 10000):
        while n % p == 0: out[p] = out.get(p, 0) + 1; n //= p
    st = [n] if n > 1 else []
    while st:
        m = st.pop()
        if isprp(m): out[m] = out.get(m, 0) + 1
        else: d = brent(m); st += [d, m // d]
    return out
SMALL = 100000; lemmas = []; done = {}
def pm_chain(nm, g, E, p):
    assert 1 < g < p and E >= 1
    bits = bin(E)[2:]; e, x = 1, g
    out = ['theorem %s : %d ^ %d %% %d = %d := by' % (nm, g, E, p, pow(g, E, p)),
           '  have h0 : %d ^ 1 %% %d = %d := pm_one (by norm_num)' % (g, p, g)]
    for i, b in enumerate(bits[1:], 1):
        if b == '0': e, x, lem = 2 * e, x * x % p, 'pm_d'
        else: e, x, lem = 2 * e + 1, x * x % p * g % p, 'pm_d1'
        out.append('  have h%d : %d ^ %d %% %d = %d := %s h%d (by norm_num) (by norm_num)' % (i, g, e, p, x, lem, i - 1))
    assert e == E and x == pow(g, E, p)
    out.append('  exact h%d' % (len(bits) - 1))
    return '\n'.join(out)
def name(p): return 'prime_%d' % p
def prove_prime(p):
    if p in done or p < SMALL: return
    f = factor(p - 1, {}); assert math.prod(a ** e for a, e in f.items()) == p - 1
    for r in sorted(f): prove_prime(r)
    g = next(a for a in range(2, 1000) if pow(a, p - 1, p) == 1 and all(pow(a, (p - 1) // r, p) != 1 for r in f))
    fl = sorted(f.items())
    L = '[' + ', '.join('(%d, %d)' % x for x in fl) + ']'
    # v2 (12 Dec 02:xx): norm_num cannot evaluate a^E % p for E > 256 (exponentiation.threshold), so every
    # modular power is proved by an explicit square-and-multiply chain (pm_one / pm_d / pm_d1, literal checks only).
    lemmas.append(pm_chain('pm_%d_f' % p, g, p - 1, p))
    for r, _ in fl: lemmas.append(pm_chain('pm_%d_%d' % (p, r), g, (p - 1) // r, p))
    cases = '\n'.join('  · exact zpow_ne\' (by norm_num) (by norm_num) pm_%d_%d (by norm_num) (by norm_num)' % (p, r) for r, _ in fl)
    lemmas.append('''theorem %s : Nat.Prime %d := by
  refine lucas_primality %d ((%d : ℕ) : ZMod %d) (zpow_of_mod' (by norm_num) pm_%d_f) ?_
  intro r hr hd
  have hf : %d - 1 = (List.map (fun x : ℕ × ℕ => x.1 ^ x.2) %s).prod := by norm_num
  have hP : ∀ x ∈ %s, Nat.Prime x.1 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with %s <;> first | %s | norm_num
  obtain ⟨x, hx, rfl⟩ := mem_of_dvd hr _ hP (hf ▸ hd)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with %s
%s''' % (name(p), p, p, g, p, p, p, L, L,
         ' | '.join('rfl' for _ in fl), (' | '.join('exact %s' % name(r) for r, _ in fl if r >= SMALL) or 'norm_num'), ' | '.join('rfl' for _ in fl), cases))
    done[p] = 1
# primality facts for small factors appear as `by norm_num` inside hP; supply them as haves:
for P in (Q1, Q2): prove_prime(P)
splits = []
for n in range(Q1 + 1, Q2):
    f = factor(n, {}); assert len(f) >= 2, ('prime power in gap', n)
    p0, e0 = min(f.items()); a = p0 ** e0; splits.append((n, a, n // a))
hdr = '''import Mathlib
/-! Theorem K range certificate, block s = %d (generated by gen_certB_lean.py, 12 Dec 2026). Standard axioms only. -/
set_option maxHeartbeats 1000000
namespace CertB%d
theorem zpow_of_mod {p a e : ℕ} (h : a ^ e %% p = 1) : ((a : ZMod p)) ^ e = 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h, Nat.cast_one]
theorem zpow_ne {p a e r : ℕ} (hp : 1 < p) (h : a ^ e %% p = r) (hr : r ≠ 1) (hrp : r < p) : ((a : ZMod p)) ^ e ≠ 1 := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod, h]
  intro h1
  have h2 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h1
  rw [ZMod.natCast_eq_natCast_iff'] at h2
  rw [Nat.mod_eq_of_lt hrp, Nat.mod_eq_of_lt hp] at h2
  exact hr h2
theorem zpow_of_mod' {p a e E : ℕ} (he : e = E) (h : a ^ E %% p = 1) : ((a : ZMod p)) ^ e = 1 := by
  subst he; exact zpow_of_mod h
theorem zpow_ne' {p a e E r : ℕ} (he : e = E) (hp : 1 < p) (h : a ^ E %% p = r) (hr : r ≠ 1) (hrp : r < p) :
    ((a : ZMod p)) ^ e ≠ 1 := by
  subst he; exact zpow_ne hp h hr hrp
theorem pm_one {a p : ℕ} (h : a < p) : a ^ 1 %% p = a := by
  rw [pow_one]; exact Nat.mod_eq_of_lt h
theorem pm_d {a p e f x y : ℕ} (h : a ^ e %% p = x) (he : 2 * e = f) (hy : x * x %% p = y) : a ^ f %% p = y := by
  subst he; rw [two_mul, pow_add, Nat.mul_mod, h, hy]
theorem pm_d1 {a p e f x y : ℕ} (h : a ^ e %% p = x) (he : 2 * e + 1 = f) (hy : x * x %% p * (a %% p) %% p = y) :
    a ^ f %% p = y := by
  subst he; rw [pow_succ, Nat.mul_mod, pm_d h rfl rfl, hy]
theorem mem_of_dvd {r : ℕ} (hr : r.Prime) : ∀ (L : List (ℕ × ℕ)), (∀ x ∈ L, Nat.Prime x.1) →
    r ∣ (L.map (fun x : ℕ × ℕ => x.1 ^ x.2)).prod → ∃ x ∈ L, r = x.1
  | [], _, h => by
    simp only [List.map_nil, List.prod_nil, Nat.dvd_one] at h
    exact absurd h hr.one_lt.ne'
  | (b, e) :: L, hL, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hr).1 h with h1 | h1
    · exact ⟨(b, e), by simp, (Nat.prime_dvd_prime_iff_eq hr (hL _ (by simp))).1 (hr.dvd_of_dvd_pow h1)⟩
    · obtain ⟨x, hx, hx2⟩ := mem_of_dvd hr L (fun x hx => hL x (List.mem_cons_of_mem _ hx)) h1
      exact ⟨x, List.mem_cons_of_mem _ hx, hx2⟩
theorem not_ipp {n a b : ℕ} (h : n = a * b) (ha : 1 < a) (hb : 1 < b) (hc : Nat.Coprime a b) : ¬ IsPrimePow n := by
  intro hp
  subst h
  rcases (Nat.Coprime.isPrimePow_dvd_mul hc hp).1 dvd_rfl with h | h
  · have := Nat.le_of_dvd (by omega) h; nlinarith
  · have := Nat.le_of_dvd (by omega) h; nlinarith
''' % (S, S)
# small primes used inside hP: give them as local haves through a simp set is fragile; instead state them as theorems
small = sorted({r for l in lemmas for r in []})
body = []
for l in lemmas:
    # replace the `assumption` path: prove each Nat.Prime fact directly
    body.append(l)
gap = Q2 - Q1 - 1
cases = '\n'.join('  · exact not_ipp (a := %d) (b := %d) (by norm_num) (by norm_num) (by norm_num) (by norm_num)' % (a, b) for (n, a, b) in splits)
Q2s = Q2 + (1 if RED else 0)
main = '''theorem gap_np : ∀ i, i < %d → ¬ IsPrimePow (%d + 1 + i) := by
  intro i hi
  interval_cases i
%s
theorem block_s%d : Nat.Prime %d ∧ Nat.Prime %d ∧ 4 ^ %d ≤ %d ∧
    2 * %d ^ 3 - %d ^ 2 - 2 * (%d - 4 ^ %d) ≤ 3 * (4 ^ %d) ^ 3 - 2 ∧
    3 * (4 ^ %d) ^ 3 - 2 < 2 * %d ^ 3 - %d ^ 2 - 2 * (%d - 4 ^ %d) ∧
    ∀ n, %d < n → n < %d → ¬ IsPrimePow n := by
  refine ⟨%s, %s, by norm_num, by norm_num, by norm_num, ?_⟩
  intro n h1 h2
  have := gap_np (n - (%d + 1)) (by omega)
  rwa [show %d + 1 + (n - (%d + 1)) = n by omega] at this
end CertB%d
#print axioms CertB%d.block_s%d
''' % (gap, Q1, cases, S, Q1, Q2s, S, Q1, Q1, Q1, Q1, S, S, S, Q2s, Q2s, Q2s, S, Q1, Q2s, name(Q1), name(Q2) if not RED else name(Q2),
       Q1, Q1, Q1, S, S, S)
src = hdr + '\n'.join(body) + '\n' + main
# hP: replace `rcases hx with ... <;> assumption` by norm_num per prime
fn = 'CertB_s%d%s.lean' % (S, '_RED' if RED else '')
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), fn), 'w').write(src)
print('GEN', fn, 'Q1', Q1, 'Q2', Q2, 'pratt lemmas', len(lemmas), 'gap', gap, 'lines', src.count('\n'))
