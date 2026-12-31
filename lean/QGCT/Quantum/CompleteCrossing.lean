module

public import QGCT.BooleanSemantics.Hamiltonian
public import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.Perm

/-!
# Splicing tours across a complete directed block

Let A and B cover the vertices, permitting overlap. Every arc from A
to B is available. Keep edges entering the complement of B from one
tour and edges leaving the complement of A from a second tour. Hall's
theorem gives a cycle cover with these choices. Each component crosses
the complete block, where two components can be joined by a swap.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace QGCT.Quantum.CompleteCrossing

variable {V : Type*} [Fintype V] [DecidableEq V] {A B : Finset V} {σ π : Perm V} {p q : V}

omit [DecidableEq V] in
lemma propagate (P : V → Prop) (h : ∀ i, P i → P (σ i))
    (hp : P p) (hs : σ.SameCycle p q) : P q := by
  obtain ⟨k,rfl⟩ := hs.exists_nat_pow_eq
  clear hs
  induction k with
  | zero => simpa using hp
  | succ k ih => rw [pow_succ',Perm.mul_apply]; exact h _ ih

/-- Swapping two edges from different cycles joins both old orbits. -/
theorem splice (hne : ¬σ.SameCycle p q) :
    ∀ x, σ.SameCycle p x ∨ σ.SameCycle q x → (σ * swap p q).SameCycle p x := by
  let τ := σ * swap p q
  have hτ (x) (hp : x ≠ p) (hq : x ≠ q) : τ x = σ x := by
    simp [τ,swap_apply_of_ne_of_ne hp hq]
  have hq : τ.SameCycle p q := by
    by_contra h
    let P (x : V) := σ.SameCycle q x ∧ τ.SameCycle p x
    have hb : P (σ q) :=
      ⟨Perm.SameCycle.rfl.apply_right,by
        rw [← show τ p = σ q by simp [τ]]
        exact Perm.SameCycle.rfl.apply_right⟩
    have he (x) (hx : P x) : P (σ x) := by
      have hp' : x ≠ p := fun hh => hne (hh ▸ hx.1.symm)
      have hq' : x ≠ q := fun hh => h (hh ▸ hx.2)
      exact ⟨hx.1.apply_right,(hτ x hp' hq') ▸ hx.2.apply_right⟩
    exact h (propagate P he hb Perm.SameCycle.rfl.apply_left).2
  have hf (x) (hx : τ.SameCycle p x) : τ.SameCycle p (σ x) := by
    by_cases hp : x = p
    · subst x
      rw [← show τ q = σ p by simp [τ]]
      exact hq.apply_right
    by_cases hq' : x = q
    · subst x
      rw [← show τ p = σ q by simp [τ]]
      exact Perm.SameCycle.rfl.apply_right
    rw [← hτ x hp hq']
    exact hx.apply_right
  intro x hx
  rcases hx with hx | hx
  · exact propagate (τ.SameCycle p) hf Perm.SameCycle.rfl hx
  exact propagate (τ.SameCycle p) hf hq hx

/-- Allowed edges of the mixed graph. -/
def Allowed (A B : Finset V) (π σ : Perm V) (p q : V) : Prop :=
  (p ∈ A ∧ q ∈ B) ∨ (q ∉ B ∧ π p = q) ∨ (p ∉ A ∧ σ p = q)

theorem cover (A B : Finset V) (π σ : Perm V) :
    ∃ ρ : Perm V, ∀ i, Allowed A B π σ i (ρ i) := by
  classical
  let S := fun i => univ.filter (Allowed A B π σ i)
  have hh (T : Finset V) : T.card ≤ (T.biUnion S).card := by
    by_cases h : ∃ i ∈ T, i ∈ A
    · obtain ⟨i,hi,ha⟩ := h
      apply card_le_card_of_injOn π _ π.injective.injOn
      intro p hp
      by_cases hb : π p ∈ B
      · exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,Or.inl ⟨ha,hb⟩⟩⟩
      exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,Or.inr (Or.inl ⟨hb,rfl⟩)⟩⟩
    apply card_le_card_of_injOn σ _ σ.injective.injOn
    intro p hp
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨mem_univ _,
      Or.inr (Or.inr ⟨fun ha => h ⟨p,hp,ha⟩,rfl⟩)⟩⟩
  obtain ⟨f,hf,hs⟩ := (all_card_le_biUnion_card_iff_existsInjective' S).mp hh
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i => (mem_filter.mp (hs i)).2⟩

lemma crossing (hA : A.Nonempty) (hB : B.Nonempty) (hu : A ∪ B = univ)
    (hπ : π.IsCycleOn Set.univ) (hσ : σ.IsCycleOn Set.univ)
    {ρ : Perm V} (hr : ∀ i, Allowed A B π σ i (ρ i)) (x : V) :
    ∃ i, ρ.SameCycle x i ∧ i ∈ A ∧ ρ i ∈ B := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  by_contra! h
  have hnot : ∀ i, ρ.SameCycle x i → i ∉ A := by
    intro i hi hai
    let P (j : V) := ρ.SameCycle x j ∧ j ∈ A
    have step (j) (hj : P j) : P (π j) ∧ π j ∉ B := by
      have hn := h j hj.1 hj.2
      have he : π j = ρ j := by
        rcases hr j with h | h | h
        · exact (hn h.2).elim
        · exact h.2
        · exact (h.1 hj.2).elim
      have hm : ρ j ∈ A ∪ B := hu.symm ▸ mem_univ _
      rw [he]
      exact ⟨⟨hj.1.apply_right,(mem_union.mp hm).resolve_right hn⟩,hn⟩
    have hp : P (π.symm b) := propagate P (fun j hj => (step j hj).1) ⟨hi,hai⟩
      (hπ.2 (Set.mem_univ i) (Set.mem_univ _))
    exact (step _ hp).2 (by simpa using hb)
  have hstep (j) (hj : ρ.SameCycle x j) : ρ.SameCycle x (σ j) := by
    by_cases he : σ j = ρ j
    · rw [he]; exact hj.apply_right
    rcases hr j with h | h | h
    · exact (hnot j hj h.1).elim
    · have hm : ρ j ∈ A ∪ B := hu.symm ▸ mem_univ _
      exact (hnot _ hj.apply_right ((mem_union.mp hm).resolve_right h.1)).elim
    exact (he h.2).elim
  exact hnot _ (propagate (ρ.SameCycle x) hstep Perm.SameCycle.rfl
    (hσ.2 (Set.mem_univ x) (Set.mem_univ a))) ha


theorem tour (hA : A.Nonempty) (hB : B.Nonempty) (hu : A ∪ B = univ)
    (hπ : π.IsCycleOn Set.univ) (hσ : σ.IsCycleOn Set.univ) :
    ∃ ρ : Perm V, ρ.IsCycleOn Set.univ ∧ ∀ i, Allowed A B π σ i (ρ i) := by
  classical
  let a := hA.choose
  let S := univ.filter fun ρ : Perm V => ∀ i, Allowed A B π σ i (ρ i)
  let orbit := fun ρ : Perm V => univ.filter (ρ.SameCycle a)
  obtain ⟨ρ₀,h₀⟩ := cover A B π σ
  have hs : S.Nonempty := ⟨ρ₀,mem_filter.mpr ⟨mem_univ _,h₀⟩⟩
  obtain ⟨ρ,hρ,hmax⟩ := exists_max_image S (fun ρ => (orbit ρ).card) hs
  have hr := (mem_filter.mp hρ).2
  have hall (b : V) : ρ.SameCycle a b := by
    by_contra h
    obtain ⟨p,hp,hpa,hpb⟩ := crossing hA hB hu hπ hσ hr a
    obtain ⟨q,hq,hqa,hqb⟩ := crossing hA hB hu hπ hσ hr b
    have hd : ¬ρ.SameCycle p q := fun hh => h (hp.trans (hh.trans hq.symm))
    let τ := ρ * swap p q
    have ht : τ ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
      by_cases hi : i = p
      · subst i
        exact Or.inl ⟨hpa,by simpa [τ] using hqb⟩
      by_cases hi' : i = q
      · subst i
        exact Or.inl ⟨hqa,by simpa [τ] using hpb⟩
      simpa [τ,swap_apply_of_ne_of_ne hi hi'] using hr i
    have he : τ.SameCycle a p := (splice hd a (Or.inl hp.symm)).symm
    have hlt : orbit ρ ⊂ orbit τ := by
      apply (ssubset_iff_of_subset ?_).mpr
      · exact ⟨b,mem_filter.mpr ⟨mem_univ _,he.trans (splice hd b (Or.inr hq.symm))⟩,
          fun hh => h (mem_filter.mp hh).2⟩
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,he.trans (splice hd i
        (Or.inl (hp.symm.trans (mem_filter.mp hi).2)))⟩
    exact (card_lt_card hlt).not_ge (hmax τ ht)
  exact ⟨ρ,⟨ρ.bijective.bijOn_univ,fun x _ y _ => (hall x).symm.trans (hall y)⟩,hr⟩

end QGCT.Quantum.CompleteCrossing
