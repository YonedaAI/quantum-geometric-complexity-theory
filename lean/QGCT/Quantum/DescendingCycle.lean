module

public import QGCT.Quantum.ArcResilience

/-!
# A directed cycle with one prescribed edge and descending ordinary steps

Reserve a small set of vertices outside the triangular input block.
A cycle can isolate all exceptional vertices by using these reserves,
then visit the remaining vertices in descending order. Insert the head
of the prescribed arc last.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Triangle

variable {m : ℕ} {B X V S : Finset (Fin m)} {σ : Perm (Fin m)} {i j : Fin m}

private lemma extend (hc : σ ∈ cyclesOn S) (hi : i ∈ S) (hj : j ∉ S) :
    σ * swap i j ∈ cyclesOn (insert j S) := by
  apply extend_mem_cyclesOn _ _ (mem_insert_self _ _)
  · simpa only [erase_insert hj] using hc
  · simpa only [erase_insert hj] using hi

/-- When clean vertices outnumber exceptions, at least one clean arc
joins two clean vertices. -/
private lemma adjacent (hc : σ ∈ cyclesOn (X ∪ B)) (h : X.card < B.card) :
    ∃ p ∈ B, σ p ∈ B := by
  have h' : X.card < (B.image σ).card := by rwa [card_image_of_injective _ σ.injective]
  obtain ⟨u, hu, hux⟩ := exists_mem_notMem_of_card_lt_card h'
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
  have hm : σ p ∈ X ∪ B := (mem_cyclesOn.mp hc).1.1.1 (mem_union_right _ hp)
  exact ⟨p, hp, (mem_union.mp hm).resolve_left hux⟩

private lemma isolated (hd : Disjoint X B) (h : X.card < B.card) :
    ∃ σ ∈ cyclesOn (X ∪ B), ∀ x ∈ X, σ x ∈ B := by
  induction X using Finset.induction_on with
  | empty =>
    obtain ⟨σ, hσ⟩ := card_pos.mp (show 0 < (cyclesOn B).card by
      rw [card_cyclesOn]; exact Nat.factorial_pos _)
    exact ⟨σ, by simpa using hσ, by simp⟩
  | @insert x X hx ih =>
    rw [card_insert_of_notMem hx] at h
    have hd' := disjoint_of_subset_left (subset_insert _ _) hd
    have hlt : X.card < B.card := by omega
    obtain ⟨σ, hs, he⟩ := ih hd' hlt
    obtain ⟨p, hp, hp'⟩ := adjacent hs hlt
    have hnew : x ∉ X ∪ B :=
      notMem_union.mpr ⟨hx, disjoint_left.mp hd (mem_insert_self _ _)⟩
    rw [insert_union]
    refine ⟨σ * swap p x, extend hs (mem_union_right _ hp) hnew, fun u hu => ?_⟩
    rcases mem_insert.mp hu with rfl | hmem
    · simpa using hp'
    have hup : u ≠ p := fun h => disjoint_left.mp hd' hmem (h.symm ▸ hp)
    have hux : u ≠ x := fun h => hx (h ▸ hmem)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hup hux]
    exact he _ hmem

/-- Off the reserve, ordinary moves descend strictly and stay away
from the exceptions. No ordinary vertex lies between their endpoints. -/
def Good (B V : Finset (Fin m)) (p q : Fin m) : Prop :=
  p ∈ B ∨ q ∈ B ∨ p ∈ V ∧ q ∈ V ∧ q < p ∧ ∀ v ∈ V, v < p → v ≤ q

private lemma descending (hd : Disjoint X B) (h : X.card < B.card)
    (hv : Disjoint V (X ∪ B)) :
    ∃ σ ∈ cyclesOn (V ∪ (X ∪ B)), (∃ p ∈ B, (σ p ∈ V ∨ σ p ∈ B) ∧ (∀ u ∈ V, u ≤ σ p)) ∧
      ∀ p ∈ V ∪ (X ∪ B), Good B V p (σ p) := by
  induction V using Finset.induction_on_max with
  | empty =>
    obtain ⟨σ, hs, he⟩ := isolated hd h
    obtain ⟨p, hp, hp'⟩ := adjacent hs h
    simp only [empty_union]
    refine ⟨σ, hs, ⟨p, hp, Or.inr hp', by simp⟩, fun u hu => ?_⟩
    rcases mem_union.mp hu with h | h
    · exact Or.inr (Or.inl (he _ h))
    · exact Or.inl h
  | insert x V hmax ih =>
    have hnew : x ∉ V ∪ (X ∪ B) := notMem_union.mpr
      ⟨fun h => (hmax _ h).false, disjoint_left.mp hv (mem_insert_self _ _)⟩
    obtain ⟨σ, hs, ⟨p, hp, hp', hpmax⟩, he⟩ := ih (disjoint_of_subset_left (subset_insert _ _) hv)
    rw [insert_union]
    refine ⟨σ * swap p x, extend hs (mem_union_right _ (mem_union_right _ hp)) hnew,
      ⟨p, hp, ?_⟩, fun u hu => ?_⟩
    · rw [Perm.mul_apply, swap_apply_left, (mem_cyclesOn.mp hs).2 _ hnew]
      refine ⟨Or.inl (mem_insert_self _ _), fun u hu => ?_⟩
      rcases mem_insert.mp hu with rfl | h
      · exact le_rfl
      · exact (hmax _ h).le
    rcases mem_insert.mp hu with rfl | hu
    · rw [Perm.mul_apply, swap_apply_right]
      rcases hp' with h | h
      · refine Or.inr (Or.inr ⟨mem_insert_self _ _, mem_insert_of_mem h, hmax _ h, ?_⟩)
        intro v hv hlt
        exact hpmax v ((mem_insert.mp hv).resolve_left hlt.ne)
      · exact Or.inr (Or.inl h)
    by_cases hup : u = p
    · exact Or.inl (hup.symm ▸ hp)
    have hux : u ≠ x := fun h => hnew (h ▸ hu)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hup hux]
    rcases he _ hu with h | h | ⟨hu', hσ, hlt, hprev⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨mem_insert_of_mem hu', mem_insert_of_mem hσ, hlt, ?_⟩)
      intro v hv hlt'
      exact hprev v ((mem_insert.mp hv).resolve_left (hlt'.trans (hmax _ hu')).ne) hlt'

/-- Prescribe i→j. Every other edge either touches a clean vertex
in B or goes strictly down on vertices outside X. -/
theorem prescribed (hi : i ∈ X) (hj : j ∈ X) (hij : i ≠ j)
    (hd : Disjoint X B) (h : X.card ≤ B.card) :
    ∃ π : Perm (Fin m), π.IsCycleOn Set.univ ∧ π i = j ∧
      ∀ p, p ≠ i → Good B (X ∪ B)ᶜ p (π p) := by
  let V := (X ∪ B)ᶜ
  have hd' : Disjoint (X.erase j) B := disjoint_of_subset_left (erase_subset _ _) hd
  have hlt : (X.erase j).card < B.card := (card_erase_lt_of_mem hj).trans_le h
  have hv : Disjoint V (X.erase j ∪ B) :=
    disjoint_of_subset_right (union_subset_union (erase_subset _ _) Subset.rfl) disjoint_compl_left
  obtain ⟨σ, hs, _, he⟩ := descending hd' hlt hv
  have hu : V ∪ (X.erase j ∪ B) = univ.erase j := by
    have hjb := disjoint_left.mp hd hj
    ext p
    by_cases hp : p = j
    · simp [hp, V, hj, hjb]
    simp [V, hp]
    tauto
  rw [hu] at hs he
  have hi' : i ∈ univ.erase j := mem_erase.mpr ⟨hij, mem_univ _⟩
  have hiB : σ i ∈ B := by
    rcases he i hi' with h | h | ⟨h, _⟩
    · exact (disjoint_left.mp hd hi h).elim
    · exact h
    · exact (mem_compl.mp h (mem_union_left _ hi)).elim
  refine ⟨σ * swap i j, mem_cyclesOn_univ.mp (extend_mem_cyclesOn hs hi' (mem_univ _)), ?_, ?_⟩
  · rw [Perm.mul_apply, swap_apply_left, (mem_cyclesOn.mp hs).2 j (notMem_erase _ _)]
  intro p hpi
  by_cases hpj : p = j
  · rw [hpj, Perm.mul_apply, swap_apply_right]
    exact Or.inr (Or.inl hiB)
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne hpi hpj]
  exact he p (mem_erase.mpr ⟨hpj, mem_univ _⟩)

end QGCT.Quantum.Triangle
