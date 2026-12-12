import QVLocal

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace QVLocal.L.A250461_RED
open QVOEIS QVLocal

/-! OEIS A250461. Name: Number of (n+1)X(1+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction. Offset 1. Data terms listed: 25 (the 25 from n = 1 on are checked here).

`a n` below is DEFINED as the number of (n+1) X 2 arrays over 0..1 obeying `QVLocal.LocRule t2 t3` (a Fintype.card
of a subtype of `Fin R → Fin 2 → Fin 2`): every 2 X 2 subblock (top-left, top-right, bottom-left, bottom-right)
passes `t2`, every entry's 3 X 3 neighbourhood (row by row, value 2 for cells outside the array) passes `t3`.
Family SUB2. The general lemma `QVLocal.loc_sound` (proved once) turns the kernel check `chk` of the
valid-state certificate (11 states, 31 pairs, boundary rows via `vE`/`uS`) into theorems about `a` itself. -/

/-- the 2 X 2 subblock test -/
def t2 : List ℕ → Bool
  | [a, b, c, d] => decide ((min (b : ℤ) a) ≤ (min (d : ℤ) c)) && decide ((min (c : ℤ) a) ≤ (min (d : ℤ) b))
  | _ => false

/-- the 3 X 3 neighbourhood test -/
def t3 : List ℕ → Bool :=
  fun _ => true

/-- Number of (n+1)X(1+1) 0..1 arrays with nondecreasing min(x(i,j),x(i,j-1)) in the i direction and nondecreasing min(x(i,j),x(i-1,j)) in the j direction. -/
noncomputable def a (n : ℕ) : ℕ := cntL 2 t2 t3 2 (n + 1)

def E : List (List ℕ) := [[0, 1, 2, 3], [4, 5], [6, 7, 8, 9], [10], [0, 1, 2, 3], [6, 7, 8, 9], [0, 1, 2, 3], [4, 5], [6, 7, 8, 9], [10], [10]]

theorem hM : QVValid.densify 11 E = QVValid.mkMV (2 ^ 2) (Q2 2 2 t2) (P3 2 2 t3) := by decide +kernel

theorem hv : ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ) = vE (2 ^ 2) (Q2 2 2 t2) (fun x y => P3 2 2 t3 x y (2 ^ 2)) := by decide +kernel

theorem hu : ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] : List ℤ) = uS (2 ^ 2) (Q2 2 2 t2) (P3 2 2 t3 (2 ^ 2)) := by decide +kernel

def C : Cert where
  M := QVValid.densify 11 E
  v := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  u := [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  n0 := 1
  early := [0]
  e := 0
  ann := [-2, 0, 3]

def claims : List Claim := [⟨[1, -3, 0, 2], 4⟩]

def data : List Int := [12, 31, 85, 233, 637, 1741, 4757, 12997, 35509, 97013, 265045, 724117, 1978325, 5404885, 14766421, 40342613, 110218069, 301121365, 822678869, 2247600469, 6140558677, 16776318293, 45833753941, 125220144469, 342107796821]

/-- the kernel check (RED: data[0] + 1, this must FAIL) -/
theorem chk : C.check 30 claims 1 data = true := by decide +kernel


end QVLocal.L.A250461_RED
