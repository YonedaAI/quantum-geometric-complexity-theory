module

public import QGCT.Resilience.Fold

/-!
# An exact balanced rule of size at most r squared, with matching order of growth
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Resilience

open Matrix QGCT.Holography
open scoped ComplexConjugate ComplexOrder Matrix.Norms.Frobenius
variable {A W I J E : Type*} [Fintype A] [Fintype W] [Fintype I] [Fintype E]

variable [Fintype J] [DecidableEq J] {F : J → I → Bool} {U : Finset J}

omit [Fintype I] in
theorem collect {H : Finset (Finset J)} (hh : H ⊆ U.powerset)
    (hd : DistinctOn (fused F) H) :
    ∃ w, Balanced F w ∧ ∑ S, w S ≠ 0 ∧
      support w ⊆ U.powerset ∧ (support w).card ≤ H.powerset.card := by
  have hc (T : ↥H.powerset) : ∃ S ⊆ U, ∀ i, sign (fused F) T.val i = sign F S i :=
    fold_sign F ((mem_powerset.mp T.property).trans hh)
  choose g hg ht using hc
  have hs : support (uses g) = univ.image g := by
    ext S
    rw [support,mem_filter,and_iff_right (mem_univ _),uses,mem_image]
    simp only [Nat.cast_ne_zero,←Nat.pos_iff_ne_zero,card_pos,Finset.Nonempty,mem_filter]
  refine ⟨uses g,?_,?_,?_,?_⟩
  · intro i j hij
    rw [count_uses]
    simp only [←ht]
    rw [←Finset.attach_eq_univ,Finset.sum_attach H.powerset (fun T => sign (fused F) T i * sign (fused F) T j),
      character_sum hd,ite_eq_right hij]
  · have he := count_uses g (fun _ => 1)
    simp only [mul_one,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe,card_powerset] at he
    rw [he]
    positivity
  · rw [hs]
    exact image_subset_iff.mpr fun x _ => mem_powerset.mpr (hg x)
  rw [hs]
  exact card_image_le.trans (by rw [card_univ,Fintype.card_coe])

theorem balanced_design [Nonempty I] (hu : DistinctOn F U) :
    ∃ R ⊆ U, R.card < Fintype.card I ∧
      ∃ w, Balanced F w ∧ ∑ S, w S ≠ 0 ∧ support w ⊆ R.powerset ∧
        (support w).card ≤ (Fintype.card I)^2 := by
  obtain ⟨R,hR,hr,H,hH,hc,hd⟩ := design hu
  obtain ⟨w,hw,hm,hs,hq⟩ := collect hH hd
  exact ⟨R,hR,hr,w,hw,hm,hs,hq.trans hc⟩
end QGCT.Resilience
