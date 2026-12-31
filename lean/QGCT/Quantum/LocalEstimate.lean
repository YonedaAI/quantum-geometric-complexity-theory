module

public import QGCT.Quantum.LocalOptimum

/-!
# Combining the local savings and label count

Every ordinary variable and every protected mask must have a surviving
owner under each local simplification. A bound on collisions between
single-owner labels then gives a lower bound on the original number
of occurrences, boundary leaves and pieces.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits

namespace QGCT.Quantum.Scope

variable {n g η : ℕ} (R : Finset (Fin g)) (F : Fin g → Piece n g)
    {S H U M A : Finset (Fin n)}

def Routed (L : Finset (Fin n)) (r : Fin n → Fin g) : Prop :=
  ∀ i ∈ L, r i ∈ owners R F i

theorem terminal_bound (hd : Disjoint M S) (hs : ∀ t ∈ R, Stable S M (F t))
    (hm : ∀ i ∈ M, 2 ≤ (owners R F i).card)
    {r : Fin n → Fin g} (hr : Routed R F (labels R F A) r)
    (hl : (labels R F A).card ≤ ((labels R F A).image r).card + η) :
    2*M.card + 4*(labels R F A).card ≤ bill R F boundary + 4*R.card + 4*η := by
  classical
  let L := labels R F A
  let T := R.filter fun t => Alone M (F t)
  have h₁ : 2*M.card ≤ bill R F (weight M) := by
    rw [Nat.two_mul]
    exact charge R F M M (fun i hi => card_pos.mp (lt_of_lt_of_le (by decide) (hm i hi))) hm le_rfl
  have h₂ : bill R F (weight M) ≤ bill R F boundary + T.card := by
    have h := sum_le_sum (s:=R) (fun t ht => terminal _ hd (hs t ht))
    rw [sum_add_distrib,← card_filter] at h
    exact h
  have h₃ : L.image r ⊆ R \ T := by
    intro t ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    obtain ⟨hR,hpos⟩ := mem_filter.mp (hr i hi)
    refine mem_sdiff.mpr ⟨hR,?_⟩
    intro hh
    obtain ⟨j,hj,b,he⟩ := (mem_filter.mp hh).2
    have hji : j = i := by
      by_contra hne
      simp [he,Term.hits,Term.tally,Tree.tally,weight,hne] at hpos
    have := hm j hj
    rw [hji,(mem_filter.mp hi).2] at this
    omega
  have h₄ := card_le_card h₃
  have h₅ := card_sdiff_add_card_eq_card (show T ⊆ R from filter_subset _ _)
  change L.card ≤ (L.image r).card + η at hl
  change 2*M.card + 4*L.card ≤ _
  omega

def Survives (S U : Finset (Fin n)) : Prop :=
  ∀ H ⊆ U, ∀ z, ∀ i ∈ S ∪ H, (owners R (residue F S H z) i).Nonempty

def RoutedBound (S U : Finset (Fin n)) (η : ℕ) : Prop :=
  ∀ H ⊆ U, ∀ z,
    let P := residue F S H z
    let L := labels R P (S ∪ H)
    ∃ r, Routed R P L r ∧ L.card ≤ (L.image r).card + η

theorem local_estimate (hd : Disjoint U S) (hs : bill R F (weight S) ≤ S.card)
    (hcover : Survives R F S U) (hlabel : RoutedBound R F S U η) :
    6*U.card + 4*S.card ≤
      2*bill R F (weight Sᶜ) + bill R F boundary + 4*R.card + 4*η := by
  obtain ⟨H,hH,z,hd₁,hd₂⟩ := optimum R F hd
  let P := residue F S H z
  let L := labels R P (S ∪ H)
  let M := (S ∪ H) \ L
  have hs' := (bill_residue R F S H z (weight S)).trans hs
  have hcov := hcover H hH z
  have hmask : S ⊆ L := by
    intro i hi
    refine mem_filter.mpr ⟨mem_union_left _ hi,?_⟩
    exact masks_fixed R P hs' (fun _ h => hcov _ (mem_union_left _ h)) hi
  have hdis := hd.mono_left hH
  have hsub : M ⊆ H := fun _ h => (mem_union.mp (mem_sdiff.mp h).1).resolve_left
    (fun h' => (mem_sdiff.mp h).2 (hmask h'))
  have hm : ∀ i ∈ M, 2 ≤ (owners R P i).card := by
    intro i hi
    have h₁ : 0 < (owners R P i).card := card_pos.mpr (hcov i (mem_sdiff.mp hi).1)
    have h₂ : (owners R P i).card ≠ 1 := fun he => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,he⟩)
    omega
  have hs'' : ∀ i ∈ H, ∀ b, S.card ≤ bill R (force P i b) (weight S) := by
    intro i hi b
    unfold P
    rw [← residue_erase F hdis hi]
    exact mask_floor R _ (fun j hj => hcover _ ((erase_subset _ _).trans hH) _ _
      (mem_union_left _ hj))
  have hstable (t) (ht : t ∈ R) := stable_of_optimum R P hdis hsub hm hs' hs'' hd₂ ht
  obtain ⟨r,hr,hl⟩ := hlabel H hH z
  have hterm := terminal_bound R P (hdis.mono_left hsub) hstable hm hr hl
  have hbound : bill R P boundary ≤ bill R F boundary := bill_residue R F _ _ _ _
  have hcost : H.card + M.card ≤ bill R P (weight Sᶜ) :=
    (charge R P H M (fun _ h => hcov _ (mem_union_right _ h)) hm hsub).trans
      (bill_input_mono R P (fun _ hi => mem_compl.mpr (disjoint_left.mp hdis hi)))
  have hcard : M.card + L.card = S.card + H.card :=
    (card_sdiff_add_card_eq_card (show L ⊆ S ∪ H from filter_subset _ _)).trans
      (card_union_of_disjoint hdis.symm)
  change 2*M.card + 4*L.card ≤ bill R P boundary + 4*R.card + 4*η at hterm
  change bill R P (weight Sᶜ) + _ ≤ _ at hd₁
  have := card_le_card hH
  omega

end QGCT.Quantum.Scope
