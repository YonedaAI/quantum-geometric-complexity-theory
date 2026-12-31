module

public import QGCT.Quantum.ArcPatterns
public import Cslib.Computability.Circuit.Boolean.Complexity

/-!
# Dependence after arbitrary partial assignments

Every nondiagonal input of directed Hamiltonian cycle remains essential
when at most (m-2)/2 other coordinates are fixed arbitrarily. Contract the
target arc, then route all the other fixed tails away from all fixed heads.
Restoring the target edge gives a cycle. Removing it forces a competing
permutation to violate one of those routing constraints.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)
open QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {n m k : ℕ}

/-- Every input in E remains essential after any assignment to at most k
other bits. The set fixed by the adversary need not lie in E. -/
def Resilient (f : BooleanFunction n) (E : Finset (Fin n)) (k : ℕ) : Prop :=
  ∀ i ∈ E, ∀ R : Finset (Fin n), i ∉ R → R.card ≤ k → ∀ z : BitString n,
    ∃ x y : BitString n, (∀ j ∈ R, x j = z j) ∧ (∀ j, j ≠ i → x j = y j) ∧ f x ≠ f y

lemma Resilient.mono {f : BooleanFunction n} {E : Finset (Fin n)} (hr : Resilient f E k)
    {l : ℕ} (hl : l ≤ k) : Resilient f E l :=
  fun i hi R hR hcard => hr i hi R hR (hcard.trans hl)

/-- The matrix coordinates that encode bona fide directed arcs. -/
def arcInputs (m : ℕ) : Finset (Fin (m * m)) := (activeArcs (m := m) univ).image finProdFinEquiv

@[simp] theorem card_arcInputs (m : ℕ) : (arcInputs m).card = m * (m - 1) := by
  rw [arcInputs, card_image_of_injective _ finProdFinEquiv.injective]
  have hz : activeArcs (m := m) ∅ = ∅ := by ext; simp
  simpa [hz] using ArcCut.active_sum (m := m) univ

private lemma cycle_avoiding (A H : Finset (Fin m)) (h : A.card + H.card < m) :
    ∃ σ : Perm (Fin m), σ.IsCycleOn Set.univ ∧ ∀ r ∈ A, σ r ∉ H := by
  by_cases ha : A = ∅
  · obtain ⟨σ, hs, _⟩ := (univ : Finset (Fin m)).exists_cycleOn
    exact ⟨σ, by simpa using hs, by simp [ha]⟩
  have hpos := card_pos.mpr (ne_empty_iff_nonempty.mp ha)
  have hlt : A.card < Hᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨v, hv, hva⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨T, ht, hcard⟩ := exists_subset_card_eq (show A.card - 1 ≤ (Hᶜ.erase v).card by
    rw [card_erase_of_mem hv]; omega)
  have hne : v ∉ T := fun hv' => notMem_erase _ _ (ht hv')
  have he : (insert v T).card = A.card := by rw [card_insert_of_notMem hne]; omega
  obtain ⟨σ, hs, him⟩ := exists_cycle_image A (insert v T) he
    (fun e => hva (e ▸ mem_insert_self _ _))
  refine ⟨σ, hs, fun r hr => ?_⟩
  have hmem := mem_image_of_mem σ hr
  rw [him] at hmem
  apply mem_compl.mp
  rcases mem_insert.mp hmem with hrv | hrt
  · exact hrv.symm ▸ hv
  · exact (mem_erase.mp (ht hrt)).2

/-- Prescribe i→j and avoid all heads in H at every *other* row in A.
The sets can overlap each other and the two distinguished vertices. -/
theorem cycle_with_avoiding_arc {i j : Fin m} (hij : i ≠ j) (A H : Finset (Fin m))
    (h : A.card + H.card + 2 ≤ m) :
    ∃ π : Perm (Fin m), π.IsCycleOn Set.univ ∧ π i = j ∧ ∀ r ∈ A, r ≠ i → π r ∉ H := by
  let B := A.image (swap i j)
  have hB : B.card + (insert j H).card < m := by
    have := card_insert_le j H
    have hb : B.card ≤ A.card := card_image_le
    omega
  obtain ⟨σ, hs, havoid⟩ := cycle_avoiding B (insert j H) hB
  obtain ⟨p, hp⟩ := σ.surjective j
  have hs' := contract_mem_cyclesOn (mem_cyclesOn_univ.mpr hs) (mem_univ _) hp
  have he := extend_mem_cyclesOn hs' (mem_erase.mpr ⟨hij, mem_univ _⟩) (mem_univ _)
  refine ⟨σ * swap p j * swap i j, mem_cyclesOn_univ.mp he, ?_, fun r hr hri => ?_⟩
  · simp [hp]
  · have hr' := havoid (swap i j r) (mem_image_of_mem _ hr)
    have h₁ : swap i j r ≠ p := by
      intro e
      apply hr'
      rw [e, hp]
      exact mem_insert_self _ _
    have h₂ : swap i j r ≠ j := fun e => hri ((swap i j).injective (e.trans (swap_apply_left i j).symm))
    rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne h₁ h₂]
    exact fun hx => hr' (mem_insert_of_mem hx)

/-- A nondiagonal coordinate remains essential after fixing any k other
matrix coordinates, as long as 2k+2 vertices are available. -/
theorem hamiltonian_resilient (hk : 2 * k + 2 ≤ m) :
    Resilient (directedHamiltonian m) (arcInputs m) k := by
  intro e he R hR hcard z
  obtain ⟨⟨i, j⟩, ha, rfl⟩ := mem_image.mp he
  have hij : i ≠ j := (mem_activeArcs.mp ha).1
  let A := R.image (fun k => (finProdFinEquiv.symm k : Arc m).1)
  let H := R.image (fun k => (finProdFinEquiv.symm k : Arc m).2)
  have hAH {p q : Fin m} (h : finProdFinEquiv (p, q) ∈ R) : p ∈ A ∧ q ∈ H := by
    constructor
    · exact mem_image.mpr ⟨_, h, by rw [Equiv.symm_apply_apply]⟩
    · exact mem_image.mpr ⟨_, h, by rw [Equiv.symm_apply_apply]⟩
  have hbound : A.card + H.card + 2 ≤ m := by
    have ha : A.card ≤ R.card := card_image_le
    have hh : H.card ≤ R.card := card_image_le
    omega
  obtain ⟨π, hπ, he, hav⟩ := cycle_with_avoiding_arc hij A H hbound
  let x := mix R z (matrixBits π)
  let y : BitString (m * m) := Function.update x (finProdFinEquiv (i, j)) false
  have hx : directedHamiltonian m x = true := by
    apply directedHamiltonian_iff.mpr
    refine ⟨π, hπ, fun p => ?_⟩
    have h : finProdFinEquiv (p, π p) ∉ R := by
      intro hp
      by_cases hpi : p = i
      · exact hR (by simpa only [hpi, he] using hp)
      · exact hav p (hAH hp).1 hpi (hAH hp).2
    simp [x, mix, h, matrixBits_finProdFinEquiv]
  refine ⟨x, y, fun l hl => by simp [x, mix, hl], fun l hl => (Function.update_of_ne hl _ _).symm,
    fun h => ?_⟩
  obtain ⟨ρ, _, hρ⟩ := directedHamiltonian_iff.mp (h.symm.trans hx)
  have hρi : ρ i ≠ j := by
    intro e
    have h := hρ i
    simp [e, y] at h
  have hprev (p : Fin m) (hp : π p ≠ ρ p) : p ∈ A ∧ ρ p ∈ H := by
    apply hAH
    by_contra hm
    have he' : finProdFinEquiv (p, ρ p) ≠ finProdFinEquiv (i, j) := by
      intro h
      obtain ⟨hpi, hpj⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      exact hρi (hpi ▸ hpj)
    have hs := hρ p
    simp [y, Function.update_of_ne he', x, mix, hm, matrixBits_finProdFinEquiv, hp] at hs
  have h₁ : π i ≠ ρ i := fun h => hρi (h.symm.trans he)
  obtain ⟨p, hp⟩ := π.surjective (ρ i)
  have hpi : p ≠ i := fun h => h₁ (h ▸ hp)
  have h₂ : π p ≠ ρ p := fun h => hpi (ρ.injective (h.symm.trans hp))
  exact hav p (hprev p h₂).1 hpi (hp.symm ▸ (hprev i h₁).2)

end QGCT.Quantum
