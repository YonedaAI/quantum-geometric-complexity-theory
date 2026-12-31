module

public import QGCT.Gap.PeriodResidual

/-!
# Fitting one integral optimum inside a sufficiently large pair

At every unsuccessful attempt remove a fractional amount up
to the next boundary. The gap in gate units stays unchanged
while the number of live coordinates decreases strictly.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Submodule

variable {A : ι → κ → ℝ} {d : ι → ℝ} {x : κ → ℝ}

variable {y : ι → ℝ}

variable {B m N : ℕ}

variable {z : κ → ℝ} {w : ι → ℝ} {T t : ℝ}

variable {L r : ℕ} {H : ℝ}

theorem Model.peel (M : Model A d B) (hL : ∀ u v, Contest A d u v →
    L ≤ (live (profile A d u v)).card) (hH : 0 ≤ H)
    (h : Contest A d x y) (hr : (live (profile A d x y)).card ≤ L+r)
    (hg : T*gap d x y ≤ H) (ht : B*H+(r+1:ℝ)*Nat.sqrt B < T) :
    ∃ m : ℕ, 0 < m ∧ m ≤ Nat.sqrt B ∧ ∃ z w, closed A d m z w ∧
      ∀ i, m*profile A d z w i ≤ T*profile A d x y i := by
  induction r using Nat.strong_induction_on generalizing x y T with
  | ind r ih =>
    have hp : 0 < T := lt_of_le_of_lt (by positivity) ht
    have hn : B*gap d x y < 1 := by
      apply lt_of_mul_lt_mul_left _ hp.le
      have := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg B)
      have : 0 ≤ (r+1:ℝ)*Nat.sqrt B := by positivity
      linarith
    obtain ⟨m,hm,hb,z,w,hq,hz⟩ := M.refinement h hn
    by_cases hf : ∀ i, m*profile A d z w i ≤ T*profile A d x y i
    · exact ⟨m,hm,hb,z,w,hq,hf⟩
    have hD : (Nat.sqrt B : ℝ) < T := by
      have h₁ := mul_nonneg (Nat.cast_nonneg B) hH
      have h₂ := mul_nonneg (Nat.cast_nonneg r : (0:ℝ) ≤ _) (Nat.cast_nonneg (Nat.sqrt B))
      linarith
    obtain ⟨t,_,hl,u,v,hu,he,hs,hh⟩ :=
      consume h hq.1 hp ((Nat.cast_le.mpr hb).trans_lt hD) hz hf
    have hc := card_lt_card hh
    have hw := hL u v hu
    have h₁ : 0 < r := by omega
    have h₂ : B*H+((↑(r-1):ℝ)+1)*Nat.sqrt B < T-t := by
      have := hl.trans_le (Nat.cast_le.mpr hb)
      rw [Nat.cast_sub h₁,Nat.cast_one]
      linarith
    obtain ⟨j,hj,hj',p,q,ha,hf'⟩ :=
      ih (r-1) (by omega) hu (by omega) (he.trans_le hg) h₂
    exact ⟨j,hj,hj',p,q,ha,fun i => (hf' i).trans (hs i)⟩

end QGCT.Gap.Cover.Determinants
