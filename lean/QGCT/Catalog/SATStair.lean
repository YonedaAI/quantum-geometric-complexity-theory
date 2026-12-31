module

public import QGCT.Catalog.SATScale
public import QGCT.Prefix.Table

/-!
# Rank criterion for a natural threshold in each column

A family of threshold columns has unbounded diagonal-section ranks
over any field precisely when its thresholds have no common bound.
The result needs no monotonicity in the column index.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Matrix Filter Finset

variable (K : Type*) [Field K] (f : ℕ → ℕ)

def staircase (m : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) K :=
  .of fun i j => if f j.val ≤ i.val then 1 else 0

theorem stair_bound (hb : ∀ j, f j ≤ b) (m : ℕ) :
    (staircase K f m).rank ≤ b+1 := by
  let A : Matrix (Fin (m+1)) (Fin (b+1)) K :=
    .of fun i u => if u.val ≤ i.val then 1 else 0
  let B : Matrix (Fin (b+1)) (Fin (m+1)) K :=
    .of fun u j => if f j.val = u.val then 1 else 0
  have he : staircase K f m = A * B := by
    ext i j
    rw [Matrix.mul_apply,sum_eq_single (⟨f j.val,Nat.lt_succ_of_le (hb _)⟩ : Fin (b+1))]
    · simp [staircase,A,B]
    · intro a _ ha
      have h : f j.val ≠ a.val := fun h => ha (Fin.ext h.symm)
      simp [B,h]
    simp
  rw [he]
  exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width A)

theorem stair_lower (s : Finset ℕ) (hs : ↑s ⊆ Set.range f) :
    ∀ᶠ m in atTop, s.card ≤ (staircase K f m).rank := by
  choose g hg using (fun u : ↥s => hs u.property)
  filter_upwards [eventually_ge_atTop (univ.sup fun u : ↥s => max u.val (g u))] with m hm
  have hu (u : ↥s) : u.val ≤ m ∧ g u ≤ m :=
    max_le_iff.mp ((le_sup (s := univ) (f := fun v : ↥s => max v.val (g v))
      (mem_univ u)).trans hm)
  let a : ↥s → Fin (m+1) := fun u => ⟨u.val,Nat.lt_succ_of_le (hu u).1⟩
  let z : ↥s → Fin (m+1) := fun u => ⟨g u,Nat.lt_succ_of_le (hu u).2⟩
  let A := (staircase K f m).submatrix a z
  have entry (i j : ↥s) : A i j = if j ≤ i then 1 else 0 := by
    change (if f (g j) ≤ i.val then (1 : K) else 0) = _
    rw [hg]
    rfl
  have ht : A.IsLowerTriangular := by
    intro i j h
    exact (entry i j).trans (ite_eq_right (not_le.mpr h))
  have hd : IsUnit A.det := by
    rw [det_of_isLowerTriangular _ ht]
    simp [entry]
  have hinv := A.rank_of_isUnit (A.isUnit_iff_isUnit_det.mpr hd)
  rw [Fintype.card_coe] at hinv
  rw [← hinv]
  exact rank_submatrix_le_of_finite_width _ a z

theorem stair_iff :
    Tendsto (fun m => (staircase K f m).rank) atTop atTop ↔ ¬ ∃ b, ∀ j, f j ≤ b := by
  constructor
  · rintro h ⟨b,hb⟩
    obtain ⟨m,hm⟩ := (h.eventually (eventually_gt_atTop (b+1))).exists
    exact hm.not_ge (stair_bound K f hb m)
  intro h
  have he : (Set.range f).Infinite := by
    rw [Set.Infinite,Set.finite_iff_bddAbove]
    exact fun ⟨b,hb⟩ => h ⟨b,fun j => hb (Set.mem_range_self j)⟩
  rw [tendsto_atTop]
  intro n
  obtain ⟨s,hs,rfl⟩ := he.exists_subset_card_eq n
  exact stair_lower K f s hs

end QGCT.Catalog.Split
