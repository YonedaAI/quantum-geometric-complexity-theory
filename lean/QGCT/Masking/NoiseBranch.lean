module

public import QGCT.Masking.NoiseVariation

/-!
# Exact conditional equality from inexact finite marginals

For two arbitrary equally tall binary tables, bounded variation on all
small column restrictions produces nonempty subtables with identical
lower order marginals. The proof uses an overlapping pattern of rows.
Split two different such rows using one more column and retain a branch
with zero discrepancy. Stability propagates this exact equality.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Positions.Stencil

namespace Noise

variable {I X : Type*} [Fintype I] [Fintype X] [DecidableEq X]
    {R P : I → X → Bool} {S : Finset X} {d m r : ℕ}

def selected (R : I → X → Bool) (S : Finset X) (u : X → Bool) :=
  univ.filter fun i => sample R S i = u

def Aligned (R P : I → X → Bool) (A B : Finset I) (m : ℕ) : Prop :=
  ∀ Y, #Y ≤ m → ∀ p : (X → Bool) → ℤ,
    ∑ i ∈ A, p (sample R Y i) = ∑ i ∈ B, p (sample P Y i)

theorem Stable.aligned (hs : Stable R P S d) {u : X → Bool} (hu : mass R P S u = 0)
    (hc : #S + m ≤ d) : Aligned R P (selected R S u) (selected P S u) m := by
  intro Y hy p
  let T := S ∪ Y
  have hst : S ⊆ T := subset_union_left
  have hyt : Y ⊆ T := subset_union_right
  have ht : #T ≤ d := (card_union_le _ _).trans ((Nat.add_le_add_left hy _).trans hc)
  let q := fun v => if clip S v = u then p (clip Y v) else 0
  have hh (Q : I → X → Bool) : ∑ i ∈ selected Q S u, p (sample Q Y i) =
      ∑ i, q (sample Q T i) := by
    rw [selected,sum_filter]
    simp only [q,sample,clip_clip hst,clip_clip hyt]
    apply sum_congr rfl
    intro i _
    split <;> simp_all only [ite_true,ite_false]
  rw [hh,hh,← sub_eq_zero,difference_sum]
  apply sum_eq_zero
  intro v hv
  have hn : clip S v ≠ u := by
    intro he
    exact mem_supp.mp hv (hs.zero hst ht (by rw [he,hu]))
  simp only [q,ite_eq_right hn,mul_zero]

theorem Stable.branch (hst : Stable R P S d) (h : variation R P S < 2 * Fintype.card I)
    (hc : #S + 1 + m ≤ d) :
    ∃ A B, A.Nonempty ∧ B.Nonempty ∧ Aligned R P A B m := by
  classical
  obtain ⟨i,j,he⟩ := overlap h
  by_cases hh : R i = P j
  · refine ⟨{i},{j},singleton_nonempty _,singleton_nonempty _,fun Y _ p => ?_⟩
    simp only [sum_singleton,sample,hh]
  obtain ⟨T,ht,hst',a,b,hab,h0⟩ := split_mixed hst (by omega) he hh
  exact ⟨selected R T (sample R T a),selected P T (sample R T a),⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩,⟨b,mem_filter.mpr ⟨mem_univ _,hab.symm⟩⟩,
    hst'.aligned h0 (by omega)⟩

theorem Bounded.branch (h : Bounded R P d r) (hr : r < 2 * Fintype.card I)
    (hc : r + 1 + m ≤ d) :
    ∃ A B, A.Nonempty ∧ B.Nonempty ∧ Aligned R P A B m := by
  obtain ⟨S,hs,hd,hst⟩ := exists_stable h.sparse
  exact hst.branch ((h S hd).trans_lt (by exact_mod_cast hr)) (by omega)

end Noise

end QGCT.Masking
