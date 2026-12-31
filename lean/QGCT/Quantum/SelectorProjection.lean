module

public import QGCT.Quantum.SelectorForcing

/-!
# Completing the matching-based projection

When the addressed bit is true, move the segment j → sⱼ → bⱼ
immediately after i, then move wᵢ after bⱼ. These two modifications
produce a single spanning cycle realizing the selected graph.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Access.Selectors

variable {m : ℕ} {X : Finset (Fin m)} {L : Finset (Fin (m*m))}
  (A : Selectors X L) {σ : Perm (Fin m)}

private lemma keep (h : A.R.Segments σ) (x : BitString (m*m)) (i j : ↥X) (p : Fin m)
    (hp : p ≠ A.b j) : A.graph σ x i j (edge p (σ p)) = true := by
  have hn : ¬(p ∈ X ∧ σ p ∈ X) := by
    rintro ⟨hx,hy⟩
    rw [(A.path h ⟨p,hx⟩).2.1] at hy
    exact A.R.freshR _ (A.sub hy)
  simp only [graph,edge_eq,hp,false_and,ite_false]
  split
  · rfl
  simp only [Routes.background,edge,Equiv.symm_apply_apply,ite_eq_right hn,decide_eq_true_eq]

private lemma special (x : BitString (m*m)) (i j : ↥X) (p q : Fin m)
    (hp : p = A.b j → q ≠ A.c j) (he : edge p q = edge (A.u i) (A.v i) ∨ A.Extra (edge p q)) :
    A.graph σ x i j (edge p q) = true := by
  rw [graph,ite_eq_right (fun h => hp (edge_eq.mp h).1 (edge_eq.mp h).2),ite_eq_left he]

theorem project (hσ : σ.IsCycleOn Set.univ) (h : A.R.Segments σ)
    (x : BitString (m*m)) (i j : ↥X) (hij : i.val ≠ j.val) :
    directedHamiltonian m (A.graph σ x i j) = x (edge i.val j.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [directedHamiltonian_iff]
  constructor
  · rintro ⟨ρ,_,hρ⟩
    have he := hρ i.val
    rw [A.forced h x i j hρ] at he
    exact (A.fixed x i j i.property j.property).symm.trans he
  intro hx
  obtain ⟨τ,hτ,hi,hr,hb,hother⟩ := move_segment hσ (A.path h j).1 (A.path h j).2.1
    (A.path h j).2.2.1 (i := i.val) (A.xr _ _) hij (A.xs _ _) (A.xb _ _) (A.xr _ _).symm
    (A.R.apart _ _) (A.rb _ _) (A.xs _ _) (A.xb _ _) (A.R.apart _ _).symm
  have hu : τ (A.u i) = A.w i := by
    rw [hother _ (A.xu _ _).symm (A.ru _ _).symm (A.ub _ _),(A.path_aux h i).1]
  obtain ⟨π,hπ,hb',hu',hw',ho⟩ := move_one hτ hu (A.ub i j).symm (A.wb _ _).symm
    (A.wu _ _).symm
  refine ⟨π,hπ,fun p => ?_⟩
  change A.graph σ x i j (edge p (π p)) = true
  by_cases hpb : p = A.b j
  · subst p
    rw [hb']
    exact A.special _ _ _ _ _ (fun _ => A.wc i j) (Or.inr (Or.inl ⟨j,i,rfl⟩))
  by_cases hpu : p = A.u i
  · subst p
    rw [hu',hother _ (A.xw _ _).symm (A.wr _ _) (A.wb _ _),(A.path_aux h i).2]
    exact A.special _ _ _ _ _ (fun h => (hpb h).elim) (Or.inl rfl)
  by_cases hpw : p = A.w i
  · subst p
    rw [hw',hb,(A.path h i).2.1]
    exact A.special _ _ _ _ _ (fun h => (hpb h).elim) (Or.inr (Or.inr (Or.inr ⟨i,rfl⟩)))
  rw [ho _ hpb hpu hpw]
  by_cases hpi : p = i.val
  · subst p
    rw [hi]
    exact (A.fixed _ _ _ i.property j.property).trans hx
  by_cases hpr : p = A.r j
  · subst p
    rw [hr,(A.path h j).2.2.2]
    exact A.special _ _ _ _ _ (fun h => (hpb h).elim) (Or.inr (Or.inr (Or.inl ⟨j,rfl⟩)))
  rw [hother _ hpi hpr hpb]
  exact A.keep h x i j p hpb

end QGCT.Quantum.Access.Selectors
