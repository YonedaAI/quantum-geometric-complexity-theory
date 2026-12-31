module

public import QGCT.Masking.TripleUniversal

/-!
# How many displacements can a universal test omit?

Every unordered pair of omitted nonzero vectors contributes a distinct
nonzero sum. Among these sums at most three may themselves be omitted,
since each such sum belongs to the single possible omitted plane.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

namespace Triples

variable {n : ℕ} {Q B : Finset (BitString n)}

def vectorSum (S : Finset (BitString n)) : BitString n :=
  center (fun x => decide (x ∈ S))

theorem vectorSum_pair {x y : BitString n} (h : x ≠ y) :
    vectorSum {x,y} = shift x y := by
  funext i
  apply zs_injective
  rw [vectorSum,center_sign,shift,zs_xor]
  have he : Quantum.accepting (fun z => decide (z ∈ ({x,y} : Finset _))) = {x,y} := by
    ext
    simp [Quantum.accepting]
  rw [he,prod_insert (by simp [h]),prod_singleton,mul_comm]

theorem pair_sum_repr {A : Finset (BitString n)} (ha : A ∈ B.powersetCard 2) :
    ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ vectorSum A = shift x y ∧ A = {x,y} := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
  exact ⟨x,hs (by simp),y,hs (by simp),hxy,vectorSum_pair hxy,rfl⟩

def sumSet (B : Finset (BitString n)) := (B.powersetCard 2).image vectorSum

theorem PairSumsInjective.card (h : PairSumsInjective B) :
    (sumSet B).card = B.card.choose 2 := by
  rw [sumSet,← card_powersetCard]
  apply card_image_of_injOn
  intro A ha C hc he
  obtain ⟨x,hx,y,hy,hxy,h₁,ha⟩ := pair_sum_repr ha
  obtain ⟨z,hz,w,hw,hzw,h₂,hc⟩ := pair_sum_repr hc
  exact ha.trans ((h x hx y hy hxy z hz w hw hzw (h₁.symm.trans (he.trans h₂))).trans hc.symm)

theorem sumSet_nonzero (B : Finset (BitString n)) :
    sumSet B ⊆ univ.erase (origin n) := by
  intro v hv
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨x,_,y,_,hxy,he,_⟩ := pair_sum_repr ha
  exact mem_erase.mpr ⟨by rwa [he,Ne,shift_eq_origin],mem_univ _⟩

theorem sum_on_plane {v : BitString n} (hv : v ∈ sumSet (omitted Q) ∩ omitted Q) :
    ∃ T, IsPlane T ∧ T ⊆ omitted Q ∧ v ∈ T := by
  obtain ⟨hs,hb⟩ := mem_inter.mp hv
  obtain ⟨A,ha,rfl⟩ := mem_image.mp hs
  obtain ⟨x,hx,y,hy,hxy,he,_⟩ := pair_sum_repr ha
  refine ⟨plane x y,plane_valid (mem_omitted.mp hx).1 (mem_omitted.mp hy).1 hxy,?_,by simp [he]⟩
  intro z hz
  rcases (mem_plane _ _ _).mp hz with h|h|h
  · exact h ▸ hx
  · exact h ▸ hy
  exact h.symm ▸ he ▸ hb

theorem Universal.inter_le (h : Universal Q) :
    (sumSet (omitted Q) ∩ omitted Q).card ≤ 3 := by
  by_cases he : (sumSet (omitted Q) ∩ omitted Q).Nonempty
  · obtain ⟨v,hv⟩ := he
    obtain ⟨S,hs,hS,_⟩ := sum_on_plane hv
    rw [← hs.card]
    apply card_le_card
    intro w hw
    obtain ⟨T,ht,hT,hwt⟩ := sum_on_plane hw
    rwa [h.onePlane _ _ hs ht hS hT]
  simp [not_nonempty_iff_eq_empty.mp he]

theorem nonzero_card (n : ℕ) : (univ.erase (origin n)).card = 2^n-1 := by
  rw [card_erase_of_mem (mem_univ _)]
  simp [BitString]

theorem Universal.omitted_bound (h : Universal Q) :
    ((omitted Q).card+1).choose 2 ≤ 2^n + 2 := by
  have hh : sumSet (omitted Q) ∪ omitted Q ⊆ univ.erase (origin n) :=
    union_subset (sumSet_nonzero _) sdiff_subset
  have hl := card_le_card hh
  rw [nonzero_card] at hl
  have ha := card_union_add_card_inter (sumSet (omitted Q)) (omitted Q)
  rw [h.pairSums.card] at ha
  have hb := h.inter_le
  rw [Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl]
  have hp : 0 < 2^n := by positivity
  omega

theorem Universal.query_bound (h : Universal Q) :
    (2^n - Q.card).choose 2 ≤ 2^n + 2 := by
  have hl : (univ.erase (origin n)).card ≤ (omitted Q).card + Q.card :=
    card_le_card_sdiff_add_card
  rw [nonzero_card] at hl
  exact (Nat.choose_le_choose 2 (by omega : 2^n - Q.card ≤ (omitted Q).card+1)).trans
    h.omitted_bound

end Triples

end QGCT.Masking
