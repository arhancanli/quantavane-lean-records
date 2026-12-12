"""gen_tk2.py (D3 step 31, split version of gen_tk.py: kernel caches grow per declaration, so checks are cut into many small theorems, 12 Dec 2026): emit a core-Lean (no imports) kernel check of Theorem K at q = 4^s.
usage: gen_tk.py q {main|red} outdir [nparts]
nparts=0: one self-contained file TK<q>.lean. nparts>0: TK<q>/Defs.lean + TK<q>/P<k>.lean + TK<q>/Main.lean (import route).
red: row 2 of E columns b*x^-1 replaced by b*x (the kummer3 red control): the coverage check must FAIL."""
import sys, os
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)
q, mode, out = int(sys.argv[1]), sys.argv[2], sys.argv[3]
nparts = int(sys.argv[4]) if len(sys.argv) > 4 else 0
M = q.bit_length() - 1
POLY = {4: 0b111, 16: 0b10011, 64: 0b1000011}[q]
N = q * q + q + 1
def mulx(a): return 2 * a if a < 2 ** (M - 1) else (2 * a) ^ POLY
def gmul(a, b):
    r = 0
    for _ in range(M):
        if b % 2 == 1: r ^= a
        a, b = mulx(a), b // 2
    return r
def gpow(a, k):
    r = 1
    for _ in range(k): r = gmul(a, r)
    return r
if q >= 64:  # step 33: table product (same values) so q = 64 generates in seconds
    _GT = [[gmul(a, b) for b in range(q)] for a in range(q)]
    gmul = lambda a, b: _GT[a][b]
C = next(c for c in range(2, q) if gpow(c, (q - 1) // 3) != 1)
ginv = [0] + [next(b for b in range(1, q) if gmul(a, b) == 1) for a in range(1, q)]
def mul3(u, v):
    return (gmul(u[0], v[0]) ^ gmul(C, gmul(u[1], v[2]) ^ gmul(u[2], v[1])),
            (gmul(u[0], v[1]) ^ gmul(u[1], v[0])) ^ gmul(C, gmul(u[2], v[2])),
            (gmul(u[0], v[2]) ^ gmul(u[1], v[1])) ^ gmul(u[2], v[0]))
def pt(i):
    if i < q * q: return (1, i // q, i % q)
    if i < q * q + q: return (0, 1, i - q * q)
    return (0, 0, 1)
def code(v): return v[0] + q * v[1] + q * q * v[2]
allv = [(a, b, c) for c in range(q) for b in range(q) for a in range(q)]
inv = {}
for i in range(N):
    p = pt(i)
    if q < 64: inv[i] = next(v for v in allv if mul3(p, v) == (1, 0, 0))
    else:  # step 33: x^-1 = x^(q^3-2) (the unique inverse; checked)
        e, r_, b_ = q ** 3 - 2, (1, 0, 0), p
        while e:
            if e & 1: r_ = mul3(r_, b_)
            b_ = mul3(b_, b_); e >>= 1
        assert mul3(p, r_) == (1, 0, 0); inv[i] = r_
bV = (0, 1, 0)
def ent(r, c):
    if c < N: return inv[c] if r == 1 else pt(c)
    i = c - N
    if r == 0: return pt(i)
    if r == 1: return mul3(bV, pt(i) if mode == 'red' else inv[i])
    return mul3(bV, pt(i))
def dot(l, w): return gmul(l[0], w[0]) ^ gmul(l[1], w[1]) ^ gmul(l[2], w[2])
MT = sum(gmul(a, b) << (M * (q * a + b)) for a in range(q) for b in range(q))
INVT = sum(ginv[a] << (M * a) for a in range(q))
INV = sum(code(inv[i]) << (3 * M * i) for i in range(N))
TREE = q >= 64  # step 33: q = 64 masks are 3 x 34.6M bits; one literal is quadratic to parse, so lines go in a binary tree
if not TREE:
    ZM = [sum(sum(1 << c for c in range(2 * N) if dot(pt(l), ent(r, c)) == 0) << (2 * N * l) for l in range(N)) for r in range(3)]
else:
    import numpy as np
    G = np.array([[gmul(a, b) for b in range(q)] for a in range(q)], dtype=np.uint8)
    P_ = np.array([pt(l) for l in range(N)], dtype=np.int64)
    ZL = []
    for r in range(3):
        Er = np.array([ent(r, c) for c in range(2 * N)], dtype=np.int64)
        D = G[P_[:, 0][:, None], Er[:, 0][None, :]] ^ G[P_[:, 1][:, None], Er[:, 1][None, :]] ^ G[P_[:, 2][:, None], Er[:, 2][None, :]]
        B = np.packbits((D == 0).astype(np.uint8), axis=1, bitorder='little')
        ZL.append([int.from_bytes(B[l].tobytes(), 'little') for l in range(N)])
        for l in (0, 1, N // 2, N - 1):  # spot check against the scalar definition
            assert ZL[r][l] == sum(1 << c for c in range(2 * N) if dot(pt(l), ent(r, c)) == 0)
    def tree(ix):
        if len(ix) == 1: return f'.leaf {ZL[TR][ix[0]]}'
        return f'.node ({tree(ix[0::2])}) ({tree(ix[1::2])})'
    ZT = []
    for TR in range(3): ZT.append(tree(list(range(N))))
# python-side coverage check (independent of Lean): pairs c1<c2, all c3>c2
def cross(u, v): return (gmul(u[1], v[2]) ^ gmul(u[2], v[1]), gmul(u[2], v[0]) ^ gmul(u[0], v[2]), gmul(u[0], v[1]) ^ gmul(u[1], v[0]))
E = [[ent(r, c) for c in range(2 * N)] for r in range(3)]
unc = 0
if q <= 4:
    for c1 in range(2 * N):
        for c2 in range(c1 + 1, 2 * N):
            ls = [cross(E[r][c1], E[r][c2]) for r in range(3)]
            for c3 in range(c2 + 1, 2 * N):
                if all(dot(ls[r], E[r][c3]) == 0 for r in range(3)): unc += 1
print(f'q={q} M={M} POLY={POLY} C={C} N={N} cols={2*N} mode={mode} python uncovered triples={unc if q <= 4 else "skipped (kummer3.c and singer_check.c checked q=16)"}')
ENT1E = 'mul3 bV (pt (c - N))' if mode == 'red' else 'mul3 bV (xinv (c - N))'
NS = f'TK{q}{"R" if mode == "red" else ""}' + os.environ.get('TK_NSX', '')   # TK_NSX: test-namespace suffix
if not TREE:
    ZMDEF = f'''def ZM (r : Nat) : Nat := if r = 0 then {ZM[0]} else if r = 1 then {ZM[1]} else {ZM[2]}
def slice (r l : Nat) : Nat := (ZM r >>> (2 * N * l)) % 2 ^ (2 * N)
'''
else:
    ZMDEF = f'''/-- line l of row r sits at the leaf reached by the binary digits of l (low digit first) -/
inductive BT where
  | leaf : Nat → BT
  | node : BT → BT → BT
def BT.get : BT → Nat → Nat
  | .leaf n, _ => n
  | .node a b, i => if i % 2 = 0 then a.get (i / 2) else b.get (i / 2)
def ZT0 : BT := {ZT[0]}
def ZT1 : BT := {ZT[1]}
def ZT2 : BT := {ZT[2]}
def ZM (r : Nat) : BT := if r = 0 then ZT0 else if r = 1 then ZT1 else ZT2
def slice (r l : Nat) : Nat := (ZM r).get l
'''
OLD_ALLB = 'def allB : Nat → (Nat → Bool) → Bool\n  | 0, _ => true\n  | n + 1, f => allB n f && f n\n\ntheorem allB_spec : ∀ (n : Nat) (f : Nat → Bool), allB n f = true → ∀ i, i < n → f i = true\n  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)\n  | n + 1, f, h, i, hi => by\n    simp only [allB, Bool.and_eq_true] at h\n    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h1 | h1\n    · exact allB_spec n f h.1 i h1\n    · subst h1; exact h.2\n'
ALLB = OLD_ALLB if not TREE else OLD_ALLB.replace('allB', 'allC') + '''
/-- step 33 (q = 64): two-level conjunction, so kernel recursion depth is about n/64 + 64, not n -/
def allB (n : Nat) (f : Nat → Bool) : Bool := allC (n / 64 + 1) (fun i => allC 64 (fun j => !(decide (i * 64 + j < n)) || f (i * 64 + j)))
theorem allB_spec (n : Nat) (f : Nat → Bool) (h : allB n f = true) (i : Nat) (hi : i < n) : f i = true := by
  have h1 := allC_spec _ _ h (i / 64) (by omega)
  have h2 := allC_spec _ _ h1 (i % 64) (by omega)
  have e : i / 64 * 64 + i % 64 = i := by omega
  rw [e, decide_eq_true hi] at h2
  simpa using h2
'''
DEFS = f'''/-! Theorem K at q = {q} (generated by gen_tk.py, desk D3 step 31, 12 Dec 2026; mode {mode}). Core Lean 4, no imports.
GF(q) = GF(2)[x]/(POLY) (POLY = {POLY} as a bit pattern), GF(q^3) = GF(q)[b]/(b^3 - C), C = {C} a non-cube (`noncube`).
Points of PG(2,q): the N = q^2+q+1 normalized vectors `pt i`. Columns c < N: B_x = (x, x^-1, x); c = N + i: E_x = (x, b x^-1, b x),
x = pt i, x^-1 = `xinv i` (checked: `inv_ok`). Claim `cphf`: any three columns c1 < c2 < c3 have a row r whose three entries
(vectors of GF(q)^3 in the basis 1, b, b^2) have nonzero determinant `det3`, i.e. are GF(q)-linearly independent. -/
namespace {NS}

def Q : Nat := {q}
def M : Nat := {M}
def POLY : Nat := {POLY}
def N : Nat := {N}
def C : Nat := {C}

def mulx (a : Nat) : Nat := if a < 2 ^ (M - 1) then 2 * a else (2 * a) ^^^ POLY
def gmulAux : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ gmulAux k (mulx a) (b / 2)
/-- schoolbook product in GF(2)[x]/(POLY) -/
def gmulDef (a b : Nat) : Nat := gmulAux M a b

def MT : Nat := {MT}
/-- table product used by the checks; `mt_ok_b` proves it equals `gmulDef` on GF(q) -/
def gmul (a b : Nat) : Nat := (MT >>> (M * (Q * a + b))) % Q

{ALLB}
theorem ofB {{p q : Nat}} (h : (p == q) = true) : p = q := beq_iff_eq.1 h
theorem ofBB {{p q : Bool}} (h : (p == q) = true) : p = q := beq_iff_eq.1 h
theorem Q_pos : 0 < Q := by decide

-- GF(q) facts, all by kernel evaluation
theorem mt_ok_b : allB Q (fun a => allB Q (fun b => gmul a b == gmulDef a b)) = true := by decide +kernel
theorem comm_b : allB Q (fun a => allB Q (fun b => gmul a b == gmul b a)) = true := by decide +kernel
theorem assoc_b : allB Q (fun a => allB Q (fun b => allB Q (fun c => gmul (gmul a b) c == gmul a (gmul b c)))) = true := by
  decide +kernel
theorem distrib_b : allB Q (fun a => allB Q (fun x => allB Q (fun y => gmul a (x ^^^ y) == (gmul a x ^^^ gmul a y)))) = true := by
  decide +kernel
theorem one_b : allB Q (fun a => gmul 1 a == a) = true := by decide +kernel
theorem zero_b : allB Q (fun a => gmul a 0 == 0) = true := by decide +kernel
theorem xorlt_b : allB Q (fun x => allB Q (fun y => decide (x ^^^ y < Q))) = true := by decide +kernel
/-- every nonzero element has an inverse: GF(2)[x]/(POLY) is a field -/
theorem inv_ex_b : allB Q (fun a => a == 0 || !(allB Q (fun b => gmul a b != 1))) = true := by decide +kernel
def gpow (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => gmul a (gpow a k)
/-- C^((q-1)/3) ≠ 1: C is a non-cube, so b^3 = C is irreducible and GF(q)[b]/(b^3 - C) = GF(q^3) -/
theorem noncube : gpow C ((Q - 1) / 3) ≠ 1 := by decide +kernel

theorem gmul_lt (a b : Nat) : gmul a b < Q := Nat.mod_lt _ Q_pos
theorem assoc {{a b c : Nat}} (ha : a < Q) (hb : b < Q) (hc : c < Q) : gmul (gmul a b) c = gmul a (gmul b c) :=
  ofB (allB_spec _ _ (allB_spec _ _ (allB_spec _ _ assoc_b a ha) b hb) c hc)
theorem distrib {{a x y : Nat}} (ha : a < Q) (hx : x < Q) (hy : y < Q) : gmul a (x ^^^ y) = (gmul a x ^^^ gmul a y) :=
  ofB (allB_spec _ _ (allB_spec _ _ (allB_spec _ _ distrib_b a ha) x hx) y hy)
theorem gmul_zero {{a : Nat}} (ha : a < Q) : gmul a 0 = 0 := ofB (allB_spec _ _ zero_b a ha)
theorem xorlt {{x y : Nat}} (hx : x < Q) (hy : y < Q) : x ^^^ y < Q := by
  have h := allB_spec _ _ (allB_spec _ _ xorlt_b x hx) y hy
  simpa using h

abbrev V := Nat × Nat × Nat
def dot (l w : V) : Nat := (gmul l.1 w.1 ^^^ gmul l.2.1 w.2.1) ^^^ gmul l.2.2 w.2.2
def cross (u v : V) : V :=
  (gmul u.2.1 v.2.2 ^^^ gmul u.2.2 v.2.1, gmul u.2.2 v.1 ^^^ gmul u.1 v.2.2, gmul u.1 v.2.1 ^^^ gmul u.2.1 v.1)
/-- determinant of the 3 x 3 matrix with rows u, v, w over GF(q) (characteristic 2: no signs) -/
def det3 (u v w : V) : Nat := dot (cross u v) w
/-- product in GF(q)[b]/(b^3 - C) on coordinates in the basis 1, b, b^2 -/
def mul3 (u v : V) : V :=
  (gmul u.1 v.1 ^^^ gmul C (gmul u.2.1 v.2.2 ^^^ gmul u.2.2 v.2.1),
   (gmul u.1 v.2.1 ^^^ gmul u.2.1 v.1) ^^^ gmul C (gmul u.2.2 v.2.2),
   (gmul u.1 v.2.2 ^^^ gmul u.2.1 v.2.1) ^^^ gmul u.2.2 v.1)
def bV : V := (0, 1, 0)
def pt (i : Nat) : V := if i < Q * Q then (1, i / Q, i % Q) else if i < Q * Q + Q then (0, 1, i - Q * Q) else (0, 0, 1)
def INV : Nat := {INV}
def unpack (e : Nat) : V := (e % Q, (e / Q) % Q, (e / Q / Q) % Q)
def xinv (i : Nat) : V := unpack (INV >>> (3 * M * i))
theorem inv_ok : allB N (fun i => mul3 (pt i) (xinv i) == (1, 0, 0)) = true := by decide +kernel

/-- the array: row r, column c -/
def ent (r c : Nat) : V :=
  if c < N then (if r = 1 then xinv c else pt c)
  else if r = 0 then pt (c - N) else if r = 1 then {ENT1E} else mul3 bV (pt (c - N))

-- certificate data: for row r and line l (= normalized functional pt l), bit c of slice r l says dot (pt l) (ent r c) = 0
def FULL : Nat := 2 ^ (2 * N) - 1
{ZMDEF}/-- line l of row r: the certificate bits agree with the incidence dot (pt l) (ent r c) = 0 for every column -/
def maskLine (r l : Nat) : Bool := allB (2 * N) (fun c => (slice r l).testBit c == (dot (pt l) (ent r c) == 0))
theorem full_b : allB (2 * N) (fun c => FULL.testBit c) = true := by decide +kernel
theorem ent_lt_b : allB 3 (fun r => allB (2 * N) (fun c =>
    decide ((ent r c).1 < Q) && decide ((ent r c).2.1 < Q) && decide ((ent r c).2.2 < Q))) = true := by decide +kernel

def INVT : Nat := {INVT}
def ginv (a : Nat) : Nat := (INVT >>> (M * a)) % Q
def scale (s : Nat) (l : V) : V := (gmul s l.1, gmul s l.2.1, gmul s l.2.2)
def nrm (l : V) : V :=
  if l.1 ≠ 0 then scale (ginv l.1) l else if l.2.1 ≠ 0 then scale (ginv l.2.1) l else scale (ginv l.2.2) l
def lid (m : V) : Nat := if m.1 = 1 then Q * m.2.1 + m.2.2 else if m.2.1 = 1 then Q * Q + m.2.2 else Q * Q + Q
def zmK (r k : Nat) (m : V) : Nat := if k < N ∧ pt k = m then slice r k else FULL
def zmL (r : Nat) (l : V) : Nat := if l = (0, 0, 0) then FULL else zmK r (lid (nrm l)) (nrm l)
def zm (r c1 c2 : Nat) : Nat := zmL r (cross (ent r c1) (ent r c2))
def pairOK (c1 c2 : Nat) : Bool := ((zm 0 c1 c2 &&& zm 1 c1 c2 &&& zm 2 c1 c2) >>> (c2 + 1)) == 0
def rowOK (c1 : Nat) : Bool := allB (2 * N - c1 - 1) (fun e => pairOK c1 (c1 + 1 + e))

theorem ginv_lt (a : Nat) : ginv a < Q := Nat.mod_lt _ Q_pos
theorem nrm_scale (l : V) : ∃ s, s < Q ∧ nrm l = scale s l := by
  unfold nrm
  split
  · exact ⟨_, ginv_lt _, rfl⟩
  · split
    · exact ⟨_, ginv_lt _, rfl⟩
    · exact ⟨_, ginv_lt _, rfl⟩
theorem cross_lt (u v : V) : (cross u v).1 < Q ∧ (cross u v).2.1 < Q ∧ (cross u v).2.2 < Q :=
  ⟨xorlt (gmul_lt _ _) (gmul_lt _ _), xorlt (gmul_lt _ _) (gmul_lt _ _), xorlt (gmul_lt _ _) (gmul_lt _ _)⟩
theorem ent_lt (r c : Nat) (hr : r < 3) (hc : c < 2 * N) : (ent r c).1 < Q ∧ (ent r c).2.1 < Q ∧ (ent r c).2.2 < Q := by
  have h := allB_spec _ _ (allB_spec _ _ ent_lt_b r hr) c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩
theorem dot_scale (s : Nat) (l w : V) (hs : s < Q) (hw : w.1 < Q ∧ w.2.1 < Q ∧ w.2.2 < Q)
    (hl : l.1 < Q ∧ l.2.1 < Q ∧ l.2.2 < Q) : dot (scale s l) w = gmul s (dot l w) := by
  obtain ⟨l0, l1, l2⟩ := l
  obtain ⟨w0, w1, w2⟩ := w
  obtain ⟨hl0, hl1, hl2⟩ := hl
  obtain ⟨hw0, hw1, hw2⟩ := hw
  simp only [dot, scale]
  rw [assoc hs hl0 hw0, assoc hs hl1 hw1, assoc hs hl2 hw2,
    ← distrib hs (gmul_lt l0 w0) (gmul_lt l1 w1), ← distrib hs (xorlt (gmul_lt l0 w0) (gmul_lt l1 w1)) (gmul_lt l2 w2)]
theorem zm_sound (hmask : ∀ r, r < 3 → ∀ l, l < N → maskLine r l = true) (r c1 c2 c3 : Nat) (hr : r < 3) (hc3 : c3 < 2 * N)
    (h : det3 (ent r c1) (ent r c2) (ent r c3) = 0) : (zm r c1 c2).testBit c3 = true := by
  have hfull : FULL.testBit c3 = true := allB_spec _ _ full_b c3 hc3
  unfold zm zmL
  split
  · exact hfull
  · unfold zmK
    split
    · rename_i hk
      obtain ⟨hkN, hpt⟩ := hk
      have hm := ofBB (allB_spec _ _ (hmask r hr _ hkN) c3 hc3)
      rw [hm, hpt]
      obtain ⟨s, hs, hsl⟩ := nrm_scale (cross (ent r c1) (ent r c2))
      rw [hsl, dot_scale s _ _ hs (ent_lt r c3 hr hc3) (cross_lt _ _)]
      unfold det3 at h
      simp [h, gmul_zero hs]
    · exact hfull

theorem cphf_of_rows (hmask : ∀ r, r < 3 → ∀ l, l < N → maskLine r l = true) (hrows : ∀ c1, c1 < 2 * N → rowOK c1 = true) :
    ∀ c1 c2 c3, c1 < c2 → c2 < c3 → c3 < 2 * N → ∃ r, r < 3 ∧ det3 (ent r c1) (ent r c2) (ent r c3) ≠ 0 := by
  intro c1 c2 c3 h12 h23 h3
  have hrow := hrows c1 (by omega)
  have hp : pairOK c1 c2 = true := by
    have h := allB_spec _ _ hrow (c2 - c1 - 1) (by omega)
    have e : c1 + 1 + (c2 - c1 - 1) = c2 := by omega
    simp only [e] at h
    exact h
  refine Classical.byContradiction (fun hne => ?_)
  have hz : ∀ r, r < 3 → det3 (ent r c1) (ent r c2) (ent r c3) = 0 := fun r hr =>
    Classical.byContradiction (fun h => hne ⟨r, hr, h⟩)
  have t0 := zm_sound hmask 0 c1 c2 c3 (by decide) h3 (hz 0 (by decide))
  have t1 := zm_sound hmask 1 c1 c2 c3 (by decide) h3 (hz 1 (by decide))
  have t2 := zm_sound hmask 2 c1 c2 c3 (by decide) h3 (hz 2 (by decide))
  have h0 := ofB hp
  have hb : ((zm 0 c1 c2 &&& zm 1 c1 c2 &&& zm 2 c1 c2) >>> (c2 + 1)).testBit (c3 - (c2 + 1)) = false := by
    rw [h0]; exact Nat.zero_testBit _
  have e : c2 + 1 + (c3 - (c2 + 1)) = c3 := by omega
  rw [Nat.testBit_shiftRight, e, Nat.testBit_and, Nat.testBit_and, t0, t1, t2] at hb
  exact absurd hb (by decide)
'''

FIN = '''
/-- THEOREM K at q = {q}: the 3 x {cols} array is a CPHF(3; {cols}, {q}, 3) -/
theorem cphf : ∀ c1 c2 c3, c1 < c2 → c2 < c3 → c3 < 2 * N → ∃ r, r < 3 ∧ det3 (ent r c1) (ent r c2) (ent r c3) ≠ 0 :=
  cphf_of_rows hmask hrows
#print axioms cphf
'''.replace('{q}', str(q)).replace('{cols}', str(2 * N))

LB, PB, TPF = int(os.environ.get('TK_LB', 4)), int(os.environ.get('TK_PB', 1500)), int(os.environ.get('TK_TPF', 8))   # lines per mask block, pairs per row block, theorems per file
def chain(var, items, ind):
    # items: (lo, len, thmname, keyargs); by_cases chain over var
    t = ''
    for k, (lo, ln, nm, ka) in enumerate(items[:-1]):
        t += f'{ind}by_cases h{k} : {var} < {lo + ln}\n{ind}· exact key {ka} {lo} {ln} {nm} (by omega) h{k}\n'
    lo, ln, nm, ka = items[-1]; t += f'{ind}exact key {ka} {lo} {ln} {nm} (by omega) (by omega)\n'
    return t
def bal(var, items, ind, dep=0):
    # balanced by_cases tree (depth log2 #items): each leaf's omega sees only ~log2 hypotheses (the linear chain gives
    # nesting depth #items = 7,789 at q = 64 and an omega context growing with it)
    if len(items) == 1:
        lo, ln, nm, ka = items[0]; return f'{ind}exact key {ka} {lo} {ln} {nm} (by omega) (by omega)\n'
    m = len(items) // 2; mid = items[m][0]
    L = bal(var, items[:m], ind + '  ', dep + 1); R = bal(var, items[m:], ind + '  ', dep + 1)
    return f'{ind}by_cases b{dep} : {var} < {mid}\n{ind}· ' + L[len(ind) + 2:] + f'{ind}· ' + R[len(ind) + 2:]
BAL = int(os.environ.get('TK_BAL', 1 if q >= 64 else 0))   # q <= 16 output stays byte-identical (linear chain)
if BAL: chain = bal
thms = []  # (file, text)
mitems = {r: [] for r in range(3)}
for r in range(3):
    for k, lo in enumerate(range(0, N, LB)):
        ln = min(LB, N - lo); nm = f'mask_{r}_{k}'
        thms.append(('M', f'theorem {nm} : allB {ln} (fun d => maskLine {r} ({lo} + d)) = true := by decide +kernel\n'))
        mitems[r].append((lo, ln, nm, str(r)))
CH = int(os.environ.get('TK_CHUNK', 0))
rows_ch = []
if CH:
    for c1 in range(2 * N - 1):
        rl = 2 * N - c1 - 1; ch = []
        for j, lo in enumerate(range(0, rl, CH)):
            ln = min(CH, rl - lo); nm = f'pr_{c1}_{j}'
            thms.append(('P', f'theorem {nm} : allB {ln} (fun e => pairOK {c1} ({c1} + 1 + ({lo} + e))) = true := by decide +kernel\n'))
            ch.append((lo, ln, nm))
        rows_ch.append((c1, ch))
ritems = []; lo = 0; k = 0
while lo < 2 * N and not CH:
    acc = 0; hi = lo
    while hi < 2 * N and (acc == 0 or acc + (2 * N - hi - 1) <= PB): acc += 2 * N - hi - 1; hi += 1
    nm = f'rows_{k}'; thms.append(('P', f'theorem {nm} : allB {hi - lo} (fun d => rowOK ({lo} + d)) = true := by decide +kernel\n'))
    ritems.append((lo, hi - lo, nm, '')); lo = hi; k += 1
pts = []
for k, lo in enumerate(range(0, N, 40)):
    ln = min(40, N - lo); pts.append(f'theorem pts_{k} : allB {ln} (fun d => allB ({lo} + d) (fun j => pt ({lo} + d) != pt j)) = true := by decide +kernel\n')
d = os.path.join(out, NS); os.makedirs(d, exist_ok=True)
open(os.path.join(d, 'Defs.lean'), 'w').write((DEFS.replace(f'namespace {NS}\n', f'namespace {NS}\nset_option maxRecDepth 100000\nnoncomputable section\n', 1) + f'\nend\nend {NS}\n') if TREE else DEFS + f'\nend {NS}\n')
hdr = f'import {NS}.Defs\nnamespace {NS}\n'
open(os.path.join(d, 'Pts.lean'), 'w').write(hdr + '/-- the N points are distinct normalized vectors, so they are all of PG(2,q) -/\n' + ''.join(pts) + f'end {NS}\n')
files = []
for kind in 'MP':
    th = [t for f, t in thms if f == kind]
    tpf = int(os.environ.get('TK_PTPF', TPF)) if kind == 'P' else TPF   # TK_PTPF: pair theorems per file (step 34)
    for j in range(0, len(th), tpf):
        nmf = f'{kind}{j // tpf}'; files.append(nmf)
        open(os.path.join(d, nmf + '.lean'), 'w').write(hdr + ''.join(th[j:j + tpf]) + f'end {NS}\n')
main = ''.join(f'import {NS}.{f}\n' for f in ['Pts'] + files) + f'namespace {NS}\n'
main += 'theorem hmask : ∀ r, r < 3 → ∀ l, l < N → maskLine r l = true := by\n  intro r hr l hl\n  have hN : N = ' + str(N) + ' := rfl\n'
main += '  have key : ∀ r0 lo len, allB len (fun d => maskLine r0 (lo + d)) = true → lo ≤ l → l < lo + len → maskLine r0 l = true := by\n'
main += '    intro r0 lo len h h1 h2\n    have h3 := allB_spec _ _ h (l - lo) (by omega)\n    have e : lo + (l - lo) = l := by omega\n    simp only [e] at h3\n    exact h3\n'
main += '  have hr3 : r = 0 ∨ r = 1 ∨ r = 2 := by omega\n  rcases hr3 with rfl | rfl | rfl\n'
for r in range(3):
    c = chain('l', mitems[r], '    '); main += '  · ' + c[4:]
main += 'theorem hrows : ∀ c1, c1 < 2 * N → rowOK c1 = true := by\n  intro c1 hc\n  have hN : N = ' + str(N) + ' := rfl\n'
main += '  have key : ∀ lo len, allB len (fun d => rowOK (lo + d)) = true → lo ≤ c1 → c1 < lo + len → rowOK c1 = true := by\n'
main += '    intro lo len h h1 h2\n    have h3 := allB_spec _ _ h (c1 - lo) (by omega)\n    have e : lo + (c1 - lo) = c1 := by omega\n    simp only [e] at h3\n    exact h3\n'
def btree(items, ind, dep, split, leaf):
    if len(items) == 1: return leaf(items[0], ind)
    m = len(items) // 2
    L = btree(items[:m], ind + '  ', dep + 1, split, leaf); R = btree(items[m:], ind + '  ', dep + 1, split, leaf)
    return f'{ind}by_cases {split(items[m], dep)}\n{ind}· ' + L[len(ind) + 2:] + f'{ind}· ' + R[len(ind) + 2:]
if CH:
    _e = '  exact absurd hb (by decide)\n'; REST = DEFS[DEFS.index('  refine Classical.byContradiction'):DEFS.index(_e) + len(_e)]
    main = main.replace('theorem hrows : ∀ c1, c1 < 2 * N → rowOK c1 = true := by\n  intro c1 hc\n  have hN : N = ' + str(N) + ' := rfl\n', '')  # step 35: drop the dangling hN line too
    main = main.replace(f'namespace {NS}\n', f'namespace {NS}\nset_option maxHeartbeats 4000000\n', 1)  # step 35: big balanced proofs
    main = main[:main.index('  have key : ∀ lo len, allB len (fun d => rowOK')]
    main += 'theorem hpairs : ∀ c1 e, c1 < 2 * N → e < 2 * N - c1 - 1 → pairOK c1 (c1 + 1 + e) = true := by\n  intro c1 e hc he\n  have hN : N = ' + str(N) + ' := rfl\n'
    main += '  have key : ∀ a lo len, allB len (fun e => pairOK a (a + 1 + (lo + e))) = true → c1 = a → lo ≤ e → e < lo + len → pairOK c1 (c1 + 1 + e) = true := by\n'
    main += '    intro a lo len h h0 h1 h2\n    subst h0\n    have h3 := allB_spec _ _ h (e - lo) (by omega)\n    have e2 : lo + (e - lo) = e := by omega\n    simp only [e2] at h3\n    exact h3\n'
    inner = lambda row, ind: btree(row[1], ind, 0, lambda it, d: f'e{d} : e < {it[0]}', lambda it, ind2: f'{ind2}exact key {row[0]} {it[0]} {it[1]} {it[2]} (by omega) (by omega) (by omega)\n')
    main += btree(rows_ch, '  ', 0, lambda it, d: f'a{d} : c1 < {it[0]}', inner)
    main += ('theorem cphf_of_pairs (hmask : ∀ r, r < 3 → ∀ l, l < N → maskLine r l = true)\n    (hpairs : ∀ c1 e, c1 < 2 * N → e < 2 * N - c1 - 1 → pairOK c1 (c1 + 1 + e) = true) :\n'
             '    ∀ c1 c2 c3, c1 < c2 → c2 < c3 → c3 < 2 * N → ∃ r, r < 3 ∧ det3 (ent r c1) (ent r c2) (ent r c3) ≠ 0 := by\n'
             '  intro c1 c2 c3 h12 h23 h3\n  have hp : pairOK c1 c2 = true := by\n    have h := hpairs c1 (c2 - c1 - 1) (by omega) (by omega)\n'
             '    have e : c1 + 1 + (c2 - c1 - 1) = c2 := by omega\n    rw [e] at h\n    exact h\n' + REST)
    FIN = FIN.replace('cphf_of_rows hmask hrows', 'cphf_of_pairs hmask hpairs')
else:
    main += chain('c1', ritems, '  ').replace('exact key  ', 'exact key ')
main += FIN + f'end {NS}\n'
open(os.path.join(d, 'Main.lean'), 'w').write(main)
print('files', len(files) + 3, 'mask thms', sum(len(v) for v in mitems.values()), 'pair thms', len(ritems), 'order: Defs Pts', ' '.join(files), 'Main')
