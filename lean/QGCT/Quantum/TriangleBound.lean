module

public import QGCT.Quantum.TriangleResilience

/-!
# Applying two-gate elimination on the forward triangle

The three-bit bound applies to the remaining arcs. Counting the two
charges together yields a leading coefficient of eleven sixths for
the number of De Morgan gates, with an explicit linear correction.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics (directedHamiltonian)
open QGCT.Quantum.Elimination (pin Constant)

namespace QGCT.Quantum

variable {m : ℕ}

namespace Triangle

lemma card_pairs (V : Finset (Fin m)) : 2 * (pairs V).card + V.card = V.card * V.card := by
  induction V using Finset.induction_on_max with
  | empty => simp [pairs]
  | insert x V hmax ih =>
    have hn : x ∉ V := fun h => (hmax _ h).false
    have he : pairs (insert x V) = pairs V ∪ (V ×ˢ {x}) := by
      ext ⟨p,q⟩
      simp only [pairs, mem_filter, mem_product, mem_insert, mem_union, mem_singleton]
      constructor
      · rintro ⟨⟨hp | hp, hq | hq⟩, hlt⟩
        · exact (hlt.ne (hp.trans hq.symm)).elim
        · exact ((hmax _ hq).not_gt (hp ▸ hlt)).elim
        · exact Or.inr ⟨hp, hq⟩
        · exact Or.inl ⟨⟨hp, hq⟩, hlt⟩
      · rintro (⟨⟨hp, hq⟩, hlt⟩ | ⟨hp, hq⟩)
        · exact ⟨⟨Or.inr hp, Or.inr hq⟩, hlt⟩
        · exact ⟨⟨Or.inr hp, Or.inl hq⟩, hq.symm ▸ hmax _ hp⟩
    have hd : Disjoint (pairs V) (V ×ˢ {x}) := by
      apply disjoint_left.mpr
      rintro ⟨p,q⟩ h h'
      have hq := (mem_product.mp (mem_filter.mp h).1).2
      exact hn ((mem_singleton.mp (mem_product.mp h').2) ▸ hq)
    rw [he, card_union_of_disjoint hd, card_product, card_singleton, mul_one,
      card_insert_of_notMem hn, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

theorem card_upper (hm : 16 < m) : 2 * (upper m).card = (m-16) * (m-17) := by
  rw [upper, card_image_of_injective _ finProdFinEquiv.injective]
  have h := card_pairs (largeVertices m)
  rw [large_card hm] at h
  rw [show m-17 = m-16-1 by omega, Nat.mul_sub_left_distrib, Nat.mul_one]
  omega

lemma remaining_card (hm : 16 < m) : 1 < (arcInputs m \ upper m).card := by
  have h := card_sdiff_add_card_eq_card (upper_subset m)
  rw [card_arcInputs] at h
  have hle : (m-16) * (m-17) ≤ m * (m-1) := Nat.mul_le_mul (by omega) (by omega)
  have hh : 16 * 16 ≤ m * (m-1) := Nat.mul_le_mul (by omega) (by omega)
  have := card_upper hm
  omega

/-- Any subfamily of the triangle can be eliminated in the prescribed
order. The value assigned at each step may depend on the circuit. -/
theorem eliminate (hm : 16 < m) (T : Finset (Fin (m*m))) (ht : T ⊆ upper m) :
    ∃ z, complexity interpretation (single (Elimination.restrict (directedHamiltonian m) T z)) +
      2 * T.card ≤ complexity interpretation (single (directedHamiltonian m)) := by
  induction T using Finset.induction_on_min_value (label (m := m)) with
  | empty =>
    refine ⟨fun _ => false, ?_⟩
    have h : Elimination.restrict (directedHamiltonian m) ∅ (fun _ => false) = directedHamiltonian m := by
      funext x
      unfold Elimination.restrict
      apply congrArg
      ext j
      simp [QGCT.BooleanSemantics.mix]
    simp [h]
  | insert e T he hmin ih =>
    have ht' := (subset_insert e T).trans ht
    obtain ⟨z, hz⟩ := ih ht'
    have hr := selected_resilient hm ht' (ht (mem_insert_self _ _)) he hmin z
    have hb (b : Bool) : ¬Constant (pin e b (Elimination.restrict (directedHamiltonian m) T z)) := by
      rw [Elimination.pin_restrict he]
      exact Elimination.varies (remaining_resilient hm ht _) (Nat.zero_lt_of_lt (remaining_card hm))
    obtain ⟨b, h⟩ := Elimination.step (hr.mono (by decide)) (mem_singleton_self e) hb
    rw [Elimination.pin_restrict he] at h
    refine ⟨Function.update z e b, ?_⟩
    rw [card_insert_of_notMem he]
    omega

end Triangle

/-- The triangular elimination bound on unrestricted De Morgan circuits. -/
theorem hamiltonian_triangle_complexity (hm : 16 < m) :
    10 * (m * (m-1)) + (m-16) * (m-17) ≤
      6 * complexity interpretation (single (directedHamiltonian m)) + 6 := by
  obtain ⟨z, hz⟩ := Triangle.eliminate hm (Triangle.upper m) Subset.rfl
  have h := (Triangle.remaining_resilient hm Subset.rfl z).refined_complexity_bound
    (Triangle.remaining_card hm)
  have hcard := card_sdiff_add_card_eq_card (Triangle.upper_subset m)
  rw [card_arcInputs] at hcard
  have := Triangle.card_upper hm
  omega

end QGCT.Quantum
