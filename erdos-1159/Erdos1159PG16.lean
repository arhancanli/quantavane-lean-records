/-
Erdős Problem #1159 (open; formal-conjectures `Erdos1159.erdos_1159`): is there C > 1 such that every finite
projective plane has a point set S with 1 ≤ |S ∩ ℓ| ≤ C for every line ℓ?
This file: the inner statement holds with C = 4 for the cyclic (Singer) projective plane of order 16
(points ℤ/273, lines D + j, D a planar difference set), proved here to be a Mathlib
`Configuration.ProjectivePlane`. By Singer's theorem (1938) this plane is PG(2,16) (not formalised here).
Kernel evaluation only on concrete Nat lists (decide +kernel); standard axioms only. D4 step 41, 12 Dec 2026.
-/
import Mathlib

namespace Erdos1159PG16

/-- Singer planar difference set mod 273 (q = 16). -/
def D : List Nat := [0, 27, 59, 75, 83, 87, 89, 90, 108, 125, 130, 159, 169, 182, 227, 236, 247]

abbrev Pt := Fin 273

structure Line where
  j : Fin 273
deriving DecidableEq

instance : Fintype Line := Fintype.ofEquiv (Fin 273) ⟨Line.mk, Line.j, fun _ => rfl, fun _ => rfl⟩

instance : Membership Pt Line := ⟨fun l p => (p.val + 273 - l.j.val) % 273 ∈ D⟩

theorem mem_iff (p : Pt) (l : Line) : p ∈ l ↔ (p.val + 273 - l.j.val) % 273 ∈ D := Iff.rfl

instance decMem (p : Pt) (l : Line) : Decidable (p ∈ l) :=
  inferInstanceAs (Decidable ((p.val + 273 - l.j.val) % 273 ∈ D))

/-- The pair (a, b) ∈ D × D with a - b ≡ δ (mod 273). -/
def rep (δ : Nat) : Nat × Nat :=
  ((D.flatMap fun a => D.map fun b => (a, b)).find? (fun ab => (ab.1 + 273 - ab.2) % 273 == δ)).getD (0, 0)

theorem rep_ok : ∀ δ ∈ List.range 273, δ ≠ 0 → (rep δ).1 ∈ D ∧ (rep δ).2 ∈ D ∧
    ((rep δ).1 + 273 - (rep δ).2) % 273 = δ ∧ (rep δ).1 < 273 ∧ (rep δ).2 < 273 := by
  decide +kernel

theorem uniq : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D,
    (a + 273 - b) % 273 = (c + 273 - d) % 273 → a = b ∨ (a = c ∧ b = d) := by
  decide +kernel

theorem one_not_mem : (1 : Nat) ∉ D := by decide

def mkP (l1 l2 : Line) : Pt :=
  ⟨(l1.j.val + (rep ((l2.j.val + 273 - l1.j.val) % 273)).1) % 273, Nat.mod_lt _ (by norm_num)⟩

theorem mkP_ax (l1 l2 : Line) (h : l1 ≠ l2) : mkP l1 l2 ∈ l1 ∧ mkP l1 l2 ∈ l2 := by
  have hne : l1.j.val ≠ l2.j.val := fun e => h (by cases l1; cases l2; simp only [Line.mk.injEq]; exact Fin.ext e)
  have hj1 := l1.j.isLt
  have hj2 := l2.j.isLt
  have hδ : (l2.j.val + 273 - l1.j.val) % 273 ≠ 0 := by omega
  obtain ⟨ha, hb, he, hal, hbl⟩ := rep_ok _ (List.mem_range.2 (Nat.mod_lt _ (by norm_num))) hδ
  rw [mem_iff, mem_iff]
  show ((l1.j.val + (rep ((l2.j.val + 273 - l1.j.val) % 273)).1) % 273 + 273 - l1.j.val) % 273 ∈ D ∧
    ((l1.j.val + (rep ((l2.j.val + 273 - l1.j.val) % 273)).1) % 273 + 273 - l2.j.val) % 273 ∈ D
  generalize (rep ((l2.j.val + 273 - l1.j.val) % 273)).1 = a at *
  generalize (rep ((l2.j.val + 273 - l1.j.val) % 273)).2 = b at *
  generalize l1.j.val = x at *
  generalize l2.j.val = y at *
  constructor
  · have e : ((x + a) % 273 + 273 - x) % 273 = a := by omega
    rw [e]; exact ha
  · have e : ((x + a) % 273 + 273 - y) % 273 = b := by omega
    rw [e]; exact hb

def mkL (p1 p2 : Pt) : Line :=
  ⟨⟨(p1.val + 273 - (rep ((p1.val + 273 - p2.val) % 273)).1) % 273, Nat.mod_lt _ (by norm_num)⟩⟩

theorem mkL_ax (p1 p2 : Pt) (h : p1 ≠ p2) : p1 ∈ mkL p1 p2 ∧ p2 ∈ mkL p1 p2 := by
  have hne : p1.val ≠ p2.val := fun e => h (Fin.ext e)
  have hp1 := p1.isLt
  have hp2 := p2.isLt
  have hδ : (p1.val + 273 - p2.val) % 273 ≠ 0 := by omega
  obtain ⟨ha, hb, he, hal, hbl⟩ := rep_ok _ (List.mem_range.2 (Nat.mod_lt _ (by norm_num))) hδ
  rw [mem_iff, mem_iff]
  show (p1.val + 273 - (p1.val + 273 - (rep ((p1.val + 273 - p2.val) % 273)).1) % 273) % 273 ∈ D ∧
    (p2.val + 273 - (p1.val + 273 - (rep ((p1.val + 273 - p2.val) % 273)).1) % 273) % 273 ∈ D
  generalize (rep ((p1.val + 273 - p2.val) % 273)).1 = a at *
  generalize (rep ((p1.val + 273 - p2.val) % 273)).2 = b at *
  generalize p1.val = x at *
  generalize p2.val = y at *
  constructor
  · have e : (x + 273 - (x + 273 - a) % 273) % 273 = a := by omega
    rw [e]; exact ha
  · have e : (y + 273 - (x + 273 - a) % 273) % 273 = b := by omega
    rw [e]; exact hb

/-- The cyclic plane of order 16 is a projective plane in Mathlib's sense. -/
instance plane : Configuration.ProjectivePlane Pt Line where
  exists_point := fun l => ⟨⟨(l.j.val + 1) % 273, Nat.mod_lt _ (by norm_num)⟩, by
    rw [mem_iff]; have := l.j.isLt
    show ¬ (((l.j.val + 1) % 273 + 273 - l.j.val) % 273 ∈ D)
    have e : ((l.j.val + 1) % 273 + 273 - l.j.val) % 273 = 1 := by omega
    rw [e]; exact one_not_mem⟩
  exists_line := fun p => ⟨⟨⟨(p.val + 272) % 273, Nat.mod_lt _ (by norm_num)⟩⟩, by
    rw [mem_iff]; have := p.isLt
    show ¬ ((p.val + 273 - (p.val + 272) % 273) % 273 ∈ D)
    have e : (p.val + 273 - (p.val + 272) % 273) % 273 = 1 := by omega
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
  exists_config := ⟨0, 91, 1, ⟨0⟩, ⟨1⟩, ⟨2⟩, by decide⟩

/-- Every line meets the 39 multiples of 7 in 1 to 4 points (kernel evaluation). -/
theorem loads_ok : ∀ l : Line, 1 ≤ (Finset.univ.filter (fun p : Pt => p.val % 7 = 0 ∧ p ∈ l)).card ∧
    (Finset.univ.filter (fun p : Pt => p.val % 7 = 0 ∧ p ∈ l)).card ≤ 4 := by
  decide +kernel

/-- Erdős #1159 with C = 4 holds for this plane: S = the 39 multiples of 7. -/
theorem cap4 : ∃ S : Set Pt, ∀ l : Line,
    1 ≤ (S ∩ {p : Pt | p ∈ l}).ncard ∧ (S ∩ {p : Pt | p ∈ l}).ncard ≤ 4 := by
  refine ⟨{p | p.val % 7 = 0}, fun l => ?_⟩
  have e : ({p : Pt | p.val % 7 = 0} ∩ {p : Pt | p ∈ l}) =
      ↑(Finset.univ.filter (fun p : Pt => p.val % 7 = 0 ∧ p ∈ l)) := by
    ext p; simp
  rw [e, Set.ncard_coe_finset]
  exact loads_ok l

/-- The same statement as an instance of the formal-conjectures shape, with the plane instance made explicit. -/
theorem erdos_1159_pg16_C4 : ∃ C : ℕ, 1 < C ∧ ∃ (_ : Configuration.ProjectivePlane Pt Line),
    ∃ S : Set Pt, ∀ l : Line, 1 ≤ (S ∩ {p : Pt | p ∈ l}).ncard ∧ (S ∩ {p : Pt | p ∈ l}).ncard ≤ 4 :=
  ⟨4, by norm_num, plane, cap4⟩

end Erdos1159PG16

#print axioms Erdos1159PG16.cap4
#print axioms Erdos1159PG16.plane
#print axioms Erdos1159PG16.erdos_1159_pg16_C4
