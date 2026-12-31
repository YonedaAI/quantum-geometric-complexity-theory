module

public import QGCT.Resilience.Halve

/-!
# A quadratic list of sign products suffices for the sharp dimension formula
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

variable {F : J → I → Bool} {U : Finset J}

omit [Fintype I] in
theorem compress (h : DistinctOn F U) (t : ℕ) (K : Finset (I × I))
    (hk : ∀ z ∈ K, z.1 ≠ z.2) (hs : ∀ z ∈ K, z.swap ∈ K)
    (ht : K.card < 2^(t+1)) :
    ∃ H ⊆ U.powerset, H.card ≤ t ∧
      ∀ z ∈ K, ∃ S ∈ H, fused F S z.1 ≠ fused F S z.2 := by
  induction t generalizing K with
  | zero =>
    simp only [zero_add,pow_one] at ht
    refine ⟨∅,empty_subset _,by simp,fun z hz => ?_⟩
    have he := card_le_one.mp (show K.card ≤ 1 by omega) z hz z.swap (hs z hz)
    exact False.elim (hk z hz (congrArg Prod.fst he))
  | succ t ih =>
    obtain ⟨S,hS,hc⟩ := halves h K hk
    have hk' : ∀ z ∈ remaining F K S, z.1 ≠ z.2 :=
      fun z hz => hk z (mem_filter.mp hz).1
    have hs' : ∀ z ∈ remaining F K S, z.swap ∈ remaining F K S := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hs z hz,he.symm⟩
    rw [pow_succ] at ht
    obtain ⟨H,hH,hh,hd⟩ := ih _ hk' hs' (by omega)
    refine ⟨insert S H,insert_subset (mem_powerset.mpr hS) hH,
      (card_insert_le _ _).trans (Nat.succ_le_succ hh),?_⟩
    intro z hz
    by_cases he : fused F S z.1 = fused F S z.2
    · obtain ⟨T,hT,hn⟩ := hd z (mem_filter.mpr ⟨hz,he⟩)
      exact ⟨T,mem_insert_of_mem hT,hn⟩
    exact ⟨S,mem_insert_self _ _,he⟩

theorem sparse [Nonempty I] (h : DistinctOn F U) :
    ∃ H ⊆ U.powerset, H.powerset.card ≤ (Fintype.card I)^2 ∧ DistinctOn (fused F) H := by
  let r := Fintype.card I
  have ht : (univ : Finset I).offDiag.card < 2^(Nat.log 2 (r^2)+1) := by
    refine lt_of_le_of_lt ?_ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
    rw [offDiag_card,card_univ,sq]
    exact Nat.sub_le _ _
  obtain ⟨H,hH,hc,hh⟩ := compress h _ _ (fun z hz => (mem_offDiag.mp hz).2.2)
    (fun z hz => mem_offDiag.mpr ⟨mem_univ _,mem_univ _,(mem_offDiag.mp hz).2.2.symm⟩) ht
  refine ⟨H,hH,?_,?_⟩
  · rw [card_powerset]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hc).trans
      (Nat.pow_log_le_self _ (pow_ne_zero _ Fintype.card_ne_zero))
  intro i j he
  by_contra hij
  obtain ⟨S,hS,hn⟩ := hh (i,j) (mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hij⟩)
  exact hn (he S hS)
end QGCT.Resilience
