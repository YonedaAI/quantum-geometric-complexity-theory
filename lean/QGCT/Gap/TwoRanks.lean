module

public import QGCT.Gap.DualRankLift

/-!
# A two-copy construction from three ranks

Prepare the two rank pools separately and exchange them. The target
is free on their union. For the intersection, a small third rank
resolves all remaining comparisons with a bounded number of NOTs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k j H : ℕ} {u v z : BitString n → ℕ} {f g : BooleanFunction n}

structure TwoRanks (u v z : BitString n → ℕ) (f : BooleanFunction n) : Prop where
  left : Monotone u
  right : Monotone v
  both : ∀ x y, x ≤ y → u x = u y → v x = v y → f x = true → f y = true
  ordered : ∀ x y, x ≤ y → (u x = u y ∨ v x = v y) → z x ≤ z y
  same : ∀ x y, x ≤ y → (u x = u y ∨ v x = v y) → z x = z y → f x = true → f y = true

theorem TwoRanks.join (ht : TwoRanks u v z f) :
    Run (invariantRules n 2) {rankPool u ∪ rankPool v} {{f}} 0 := by
  apply hull_run
  apply Set.singleton_subset_iff.mpr
  apply (hull_two ((rankPool_constants u).mono Set.subset_union_left)).mpr
  intro x y h
  obtain ⟨hxy,hu⟩ := rankPool_precedes ht.left (h.restrict Set.subset_union_left)
  exact ht.both x y hxy hu (rankPool_precedes ht.right (h.restrict Set.subset_union_right)).2

theorem common_mem (h : ∀ x y, x ≤ y → (u x = u y ∨ v x = v y) → g x = true → g y = true) :
    g ∈ rankPool u ∩ rankPool v := by
  constructor
  · intro x y hxy he
    exact h x y hxy (Or.inl (by simpa using he))
  intro x y hxy he
  exact h x y hxy (Or.inr (by simpa using he))

theorem TwoRanks.meet_order (ht : TwoRanks u v z f) {x y : BitString n}
    (h : precedes (rankPool u ∩ rankPool v) x y) : z x ≤ z y := by
  let g := fun w => decide (z x ≤ z w)
  have hg : g ∈ rankPool u ∩ rankPool v := by
    apply common_mem
    intro a b ha hb
    simp only [g,decide_eq_true_eq]
    exact fun hh => hh.trans (ht.ordered _ _ ha hb)
  exact of_decide_eq_true (h g hg (decide_eq_true le_rfl))

theorem TwoRanks.meet_equal (ht : TwoRanks u v z f) {x y : BitString n}
    (h : precedes (rankPool u ∩ rankPool v) x y) (he : z x = z y) :
    f x = true → f y = true := by
  let g := fun w => decide (z x < z w ∨ (z x = z w ∧ f w = true))
  have hg : g ∈ rankPool u ∩ rankPool v := by
    apply common_mem
    intro a b ha hb
    have hu := ht.ordered _ _ ha hb
    simp only [g,decide_eq_true_eq]
    rintro (hh | ⟨hh,hf⟩)
    · exact Or.inl (hh.trans_le hu)
    rcases hu.eq_or_lt with hc | hc
    · exact Or.inr ⟨hh.trans hc,ht.same _ _ ha hb hc hf⟩
    exact Or.inl (hh ▸ hc)
  intro hx
  have hh := h g hg (decide_eq_true (Or.inr ⟨rfl,hx⟩))
  exact ((of_decide_eq_true hh).resolve_left (not_lt.mpr he.ge)).2

theorem TwoRanks.meet (ht : TwoRanks u v z f) (hj : ∀ x, z x < 2^j) :
    ∃ c ≤ j, Run (invariantRules n 2) {rankPool u ∩ rankPool v} {{f}} c := by
  have hc : HasConstants (rankPool u ∩ rankPool v) :=
    fun a => ⟨rankPool_constants _ a,rankPool_constants _ a⟩
  apply relative_two hc z (fun _ _ h => ht.meet_order h) _ hj
  rintro x y h he _ hf
  rw [Set.mem_singleton_iff.mp hf]
  exact ht.meet_equal h he

theorem TwoRanks.batch (ht : TwoRanks u v z f) (hu : OnSide false H u) (hv : OnSide true H v)
    (hb : ∀ x, v x ≤ H) (hk : H < 2^k) (hj : ∀ x, z x < 2^j) :
    invariantCost 2 {f} 2 ≤ 2*(1+k)+j := by
  have hl (x) : u x ≤ H := by
    have hh : u x+u (mirror x) < H := hu x
    omega
  have h₁ := orientedCost ht.left hl hu (rankPool_fits u) hk
  have h₂ := orientedCost ht.right hb hv (rankPool_fits v) hk
  have hh := ((starting_run 2 (rankPool u)).add (starting_run 2 (rankPool v))).trans
    (visible_run 2 (exchange_run _ _))
  obtain ⟨c,hc,hr⟩ := ht.meet hj
  have he := hh.trans (ht.join.add hr)
  apply le_trans _ (show _ ≤ 2*(1+k)+j from
    (by omega : profileCost 2 (rankPool u)+profileCost 2 (rankPool v)+0+(0+c) ≤ _))
  apply cost_le
  rw [two_nsmul,two_nsmul]
  exact he

end QGCT.Gap.Slices
