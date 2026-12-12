/-
Erdős Problem #1159 (open; formal-conjectures `Erdos1159.erdos_1159`): is there C > 1 such that every finite
projective plane has a point set S with 1 ≤ |S ∩ ℓ| ≤ C for every line ℓ?
This file: the inner statement holds with C = 4 for the cyclic (Singer) projective plane of order 11
(points ℤ/133, lines D + j, D a planar difference set), proved here to be a Mathlib
`Configuration.ProjectivePlane`. By Singer's theorem (1938) this plane is PG(2,16) (not formalised here).
Kernel evaluation only on concrete Nat lists (decide +kernel); standard axioms only. D4 step 42 (PG16 template of step 41), 12 Dec 2026.
-/
import Mathlib

namespace Erdos1159PG11

/-- Singer planar difference set mod 133 (q = 11). -/
def D : List Nat := [12, 30, 34, 39, 45, 64, 96, 108, 122, 124, 125, 132]

abbrev Pt := Fin 133

structure Line where
  j : Fin 133
deriving DecidableEq

instance : Fintype Line := Fintype.ofEquiv (Fin 133) ⟨Line.mk, Line.j, fun _ => rfl, fun _ => rfl⟩

instance : Membership Pt Line := ⟨fun l p => (p.val + 133 - l.j.val) % 133 ∈ D⟩

theorem mem_iff (p : Pt) (l : Line) : p ∈ l ↔ (p.val + 133 - l.j.val) % 133 ∈ D := Iff.rfl

instance decMem (p : Pt) (l : Line) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable ((p.val + 133 - l.j.val) % 133 ∈ D))

/-- The pair (a, b) ∈ D × D with a - b ≡ δ (mod 133). -/
def rep (δ : Nat) : Nat × Nat :=
  ((D.flatMap fun a => D.map fun b => (a, b)).find? (fun ab => (ab.1 + 133 - ab.2) % 133 == δ)).getD (0, 0)

theorem rep_ok : ∀ δ ∈ List.range 133, δ ≠ 0 → (rep δ).1 ∈ D ∧ (rep δ).2 ∈ D ∧
    ((rep δ).1 + 133 - (rep δ).2) % 133 = δ ∧ (rep δ).1 < 133 ∧ (rep δ).2 < 133 := by
  decide +kernel

theorem uniq : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
    (a + 133 - b) % 133 = (c + 133 - d) % 133 → a = b ∨ (a = c ∧ b = d) := by
  decide +kernel

theorem one_not_mem : (1 : Nat) ∉ D := by decide

def mkP (l1 l2 : Line) : Pt :=
  ⟨(l1.j.val + (rep ((l2.j.val + 133 - l1.j.val) % 133)).1) % 133, Nat.mod_lt _ (by norm_num)⟩

theorem mkP_ax (l1 l2 : Line) (h : l1 ≠ l2) : mkP l1 l2 ∈ l1 ∧ mkP l1 l2 ∈ l2 := by
  have hne : l1.j.val ≠ l2.j.val := fun e => h (by cases l1; cases l2; simp only [Line.mk.injEq]; exact Fin.ext e)
  have hj1 := l1.j.isLt
  have hj2 := l2.j.isLt
  have hδ : (l2.j.val + 133 - l1.j.val) % 133 ≠ 0 := by omega
  obtain ⟨ha, hb, he, hal, hbl⟩ := rep_ok _ (List.mem_range.2 (Nat.mod_lt _ (by norm_num))) hδ
  rw [mem_iff, mem_iff]
  show ((l1.j.val + (rep ((l2.j.val + 133 - l1.j.val) % 133)).1) % 133 + 133 - l1.j.val) % 133 ∈ D ∧
    ((l1.j.val + (rep ((l2.j.val + 133 - l1.j.val) % 133)).1) % 133 + 133 - l2.j.val) % 133 ∈ D
  generalize (rep ((l2.j.val + 133 - l1.j.val) % 133)).1 = a at *
  generalize (rep ((l2.j.val + 133 - l1.j.val) % 133)).2 = b at *
  generalize l1.j.val = x at *
  generalize l2.j.val = y at *
  constructor
  · have e : ((x + a) % 133 + 133 - x) % 133 = a := by omega
    rw [e]; exact ha
  · have e : ((x + a) % 133 + 133 - y) % 133 = b := by omega
    rw [e]; exact hb

def mkL (p1 p2 : Pt) : Line :=
  ⟨⟨(p1.val + 133 - (rep ((p1.val + 133 - p2.val) % 133)).1) % 133, Nat.mod_lt _ (by norm_num)⟩⟩

theorem mkL_ax (p1 p2 : Pt) (h : p1 ≠ p2) : p1 ∈ mkL p1 p2 ∧ p2 ∈ mkL p1 p2 := by
  have hne : p1.val ≠ p2.val := fun e => h (Fin.ext e)
  have hp1 := p1.isLt
  have hp2 := p2.isLt
  have hδ : (p1.val + 133 - p2.val) % 133 ≠ 0 := by omega
  obtain ⟨ha, hb, he, hal, hbl⟩ := rep_ok _ (List.mem_range.2 (Nat.mod_lt _ (by norm_num))) hδ
  rw [mem_iff, mem_iff]
  show (p1.val + 133 - (p1.val + 133 - (rep ((p1.val + 133 - p2.val) % 133)).1) % 133) % 133 ∈ D ∧
    (p2.val + 133 - (p1.val + 133 - (rep ((p1.val + 133 - p2.val) % 133)).1) % 133) % 133 ∈ D
  generalize (rep ((p1.val + 133 - p2.val) % 133)).1 = a at *
  generalize (rep ((p1.val + 133 - p2.val) % 133)).2 = b at *
  generalize p1.val = x at *
  generalize p2.val = y at *
  constructor
  · have e : (x + 133 - (x + 133 - a) % 133) % 133 = a := by omega
    rw [e]; exact ha
  · have e : (y + 133 - (x + 133 - a) % 133) % 133 = b := by omega
    rw [e]; exact hb

/-- The cyclic plane of order 11 is a projective plane in Mathlib's sense. -/
instance plane : Configuration.ProjectivePlane Pt Line where
  exists_point := fun l => ⟨⟨(l.j.val + 1) % 133, Nat.mod_lt _ (by norm_num)⟩, by
    rw [mem_iff]; have := l.j.isLt
    show ¬ (((l.j.val + 1) % 133 + 133 - l.j.val) % 133 ∈ D)
    have e : ((l.j.val + 1) % 133 + 133 - l.j.val) % 133 = 1 := by omega
    rw [e]; exact one_not_mem⟩
  exists_line := fun p => ⟨⟨⟨(p.val + 132) % 133, Nat.mod_lt _ (by norm_num)⟩⟩, by
    rw [mem_iff]; have := p.isLt
    show ¬ ((p.val + 133 - (p.val + 132) % 133) % 133 ∈ D)
    have e : (p.val + 133 - (p.val + 132) % 133) % 133 = 1 := by omega
    rw [e]; exact one_not_mem⟩
  eq_or_eq := by
    intro p1 p2 l1 l2 h1 h2 h3 h4
    rw [mem_iff] at h1 h2 h3 h4
    have hp1 := p1.isLt
    have hp2 := p2.isLt
    have hx := l1.j.isLt
    have hy := l2.j.isLt
    rcases uniq _ h1 _ h2 _ h3 _ h4 (by omega) with e | ⟨e, -⟩
    · left; exact Fin.ext (by omega)
    · right
      cases l1 with | mk j1 => cases l2 with | mk j2 =>
      simp only [Line.mk.injEq]; exact Fin.ext (by simp only at e hx hy; omega)
  mkPoint := fun {l1 l2} _ => mkP l1 l2
  mkPoint_ax := fun {l1 l2} h => mkP_ax l1 l2 h
  mkLine := fun {p1 p2} _ => mkL p1 p2
  mkLine_ax := fun {p1 p2} h => mkL_ax p1 p2 h
  exists_config := ⟨0, 124, 1, ⟨1⟩, ⟨2⟩, ⟨0⟩, by decide⟩

/-- The witness set S (21 points, found by an exact MILP search; checked here by the kernel). -/
def S : List Nat := [0, 18, 20, 23, 29, 30, 46, 53, 54, 56, 58, 62, 68, 71, 96, 97, 98, 99, 105, 113, 132]

/-- Every line meets S in 1 to 4 points (kernel evaluation). -/
theorem loads_ok : ∀ l : Line, 1 ≤ (Finset.univ.filter (fun p : Pt => p.val ∈ S ∧ p ∈ l)).card ∧
    (Finset.univ.filter (fun p : Pt => p.val ∈ S ∧ p ∈ l)).card ≤ 4 := by
  decide +kernel

theorem cap : ∃ T : Set Pt, ∀ l : Line,
    1 ≤ (T ∩ {p : Pt | p ∈ l}).ncard ∧ (T ∩ {p : Pt | p ∈ l}).ncard ≤ 4 := by
  refine ⟨{p | p.val ∈ S}, fun l => ?_⟩
  have e : ({p : Pt | p.val ∈ S} ∩ {p : Pt | p ∈ l}) =
      ↑(Finset.univ.filter (fun p : Pt => p.val ∈ S ∧ p ∈ l)) := by
    ext p; simp
  rw [e, Set.ncard_coe_finset]
  exact loads_ok l

theorem erdos_1159_pg11_C4 : ∃ C : ℕ, 1 < C ∧ ∃ (_ : Configuration.ProjectivePlane Pt Line),
    ∃ T : Set Pt, ∀ l : Line, 1 ≤ (T ∩ {p : Pt | p ∈ l}).ncard ∧ (T ∩ {p : Pt | p ∈ l}).ncard ≤ 4 :=
  ⟨4, by norm_num, plane, cap⟩

end Erdos1159PG11

#print axioms Erdos1159PG11.plane
#print axioms Erdos1159PG11.erdos_1159_pg11_C4
