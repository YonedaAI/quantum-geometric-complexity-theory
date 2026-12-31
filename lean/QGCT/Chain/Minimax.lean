module

public import QGCT.Chain.Design

/-!
# Sharp probability threshold for forcing a rank by one distribution on columns
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Chain

open Matrix
variable {I J : Type*} [LinearOrder I] [Fintype J]
variable {U A : Matrix I J ℝ} {w : J → ℝ} {ε : ℝ}

variable [Fintype I] {k : ℕ}

def Demands (U : Matrix I J ℝ) (ε : ℝ) (k : ℕ) : Prop :=
  ∃ w : J → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧ ∀ A, Close w ε U A → k ≤ A.rank

theorem minimax (h : Nested U) (e : 0 ≤ ε) (hk : 0 < k) :
    Demands U ε k ↔ k ≤ U.rank ∧ (2*(k:ℝ)-1)*ε < 1 := by
  constructor
  · rintro ⟨w,hw,ht,hH⟩
    exact necessary h hw ht e hk hH
  rintro ⟨hr,hd⟩
  obtain ⟨s,hs,hp⟩ := separate h hr
  rw [←hs] at hk hd
  obtain ⟨w,hw,ht,hp'⟩ := design h hp e (card_pos.mp hk) hd
  exact ⟨w,hw,ht,fun A hc => hs ▸ rank_lower h hw hp' hc⟩

theorem bounded (h : Nested U) (e : 0 ≤ ε) (hk : 0 < k)
    (hd : 1 ≤ (2*(k:ℝ)-1)*ε) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1) :
    ∃ A, Close w ε U A ∧ A.rank < k := by
  by_contra! hn
  exact hd.not_gt ((minimax h e hk).mp ⟨w,hw,ht,hn⟩).2
end QGCT.Chain
