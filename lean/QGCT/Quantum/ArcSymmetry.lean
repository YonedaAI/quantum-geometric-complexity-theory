module

public import QGCT.Quantum.RectangleBackbone
public import QGCT.Quantum.ArcTransport

/-!
# Positioning the elimination rectangle

The vertex permutation group acts transitively on nondiagonal arcs.
Averaging places at least a fifth of any candidate family into the
rectangle. Transport resilience back to the original coordinates.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open QGCT.BooleanSemantics

namespace QGCT.Quantum

variable {n m k : ℕ}

lemma mix_transport (e : Perm (Fin n)) (S : Finset (Fin n)) (x y : BitString n) :
    mix (S.image e) (x ∘ e.symm) (y ∘ e.symm) = mix S x y ∘ e.symm := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  simp [mix]

lemma ZeroResilient.transport {f g : BooleanFunction n} {E : Finset (Fin n)}
    (hf : ZeroResilient f E k) (e : Perm (Fin n)) (he : ∀ x, f (x ∘ e.symm) = g x) :
    ZeroResilient g (E.image e.symm) k := by
  intro U hu i hi R hr hcard z
  have hmap (p : Fin n) : p ∈ E.image e.symm ↔ e p ∈ E := by
    simp [mem_image,Equiv.symm_apply_eq]
  have hsub : U.image e ⊆ E := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (hmap q).mp (hu hq)
  have hei : e i ∈ E \ U.image e :=
    mem_sdiff.mpr ⟨(hmap _).mp (mem_sdiff.mp hi).1,by simpa using (mem_sdiff.mp hi).2⟩
  obtain ⟨x,y,hx,hxy,hne⟩ := hf _ hsub (e i) hei (R.image e) (by simpa using hr)
    (card_image_le.trans hcard) (z ∘ e.symm)
  refine ⟨x ∘ e,y ∘ e,fun j hj => ?_,fun j hji => hxy _ (e.injective.ne hji),?_⟩
  · simpa using hx _ (mem_image_of_mem e hj)
  have hback (w : BitString n) :
      Elimination.restrict f (U.image e) (fun _ => false) w =
      Elimination.restrict g U (fun _ => false) (w ∘ e) := by
    unfold Elimination.restrict
    rw [← he _,← mix_transport]
    simp [Function.comp_def]
  rwa [hback,hback] at hne

namespace Backbone

def relabel (ρ : Perm (Fin m)) : Perm (Fin (m*m)) :=
  finProdFinEquiv.symm.trans ((ρ.prodCongr ρ).trans finProdFinEquiv)

@[simp] lemma relabel_edge (ρ : Perm (Fin m)) (p q : Fin m) :
    relabel ρ (finProdFinEquiv (p,q)) = finProdFinEquiv (ρ p,ρ q) := by
  simp [relabel]

theorem invariant (ρ : Perm (Fin m)) (x : BitString (m*m)) :
    directedHamiltonian m (x ∘ (relabel ρ).symm) = directedHamiltonian m x := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have hh := (ArcCut.mapsCycles_relabel ρ.symm).push _ h
    change directedHamiltonian m ((x ∘ (relabel ρ).symm) ∘ relabel ρ) = true at hh
    simpa [Function.comp_def] using hh
  · exact (ArcCut.mapsCycles_relabel ρ).push _

private lemma transitive {i j : Fin (m*m)} (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) :
    ∃ ρ : Perm (Fin m), relabel ρ i = j := by
  obtain ⟨⟨a,b⟩,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨p,q⟩,hp,rfl⟩ := mem_image.mp hj
  have hab : a ≠ b := (mem_activeArcs.mp ha).1
  have hpq : p ≠ q := (mem_activeArcs.mp hp).1
  let σ := swap a p
  have he : σ a = p := swap_apply_left _ _
  have hne : p ≠ σ b := fun h => hab (σ.injective (he.trans h))
  refine ⟨swap (σ b) q * σ, ?_⟩
  rw [relabel_edge, Perm.mul_apply, Perm.mul_apply, he, swap_apply_of_ne_of_ne hne hpq,
    swap_apply_left]

private def hits (k : ℕ) (i : Fin (m*m)) :=
  univ.filter fun ρ : Perm (Fin m) => relabel ρ i ∈ rectangle m k

private lemma hits_le {i : Fin (m*m)} (hi : i ∈ arcInputs m) (j : Fin (m*m)) (k : ℕ) :
    (hits k j).card ≤ (hits k i).card := by
  by_cases hj : j ∈ arcInputs m
  · obtain ⟨ρ,rfl⟩ := transitive hi hj
    apply card_le_card_of_injOn (fun σ => σ * ρ) _ (Equiv.mulRight ρ).injective.injOn
    intro σ hσ
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h := (mem_filter.mp hσ).2
    rw [relabel_edge,relabel_edge] at h
    rw [relabel_edge]
    exact h
  have hz : hits k j = ∅ := by
    apply eq_empty_of_forall_notMem
    intro ρ hρ
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
    have h := (mem_filter.mp hρ).2
    rw [relabel_edge,mem_rectangle] at h
    have hab : a ≠ b := fun e => (h.2.1.trans_le h.2.2).ne (congrArg (fun i => (ρ i).val) e)
    exact hj (mem_image.mpr ⟨(a,b),mem_activeArcs.mpr ⟨hab,mem_univ _⟩,rfl⟩)
  simp [hz]

private lemma frequency (hm : 60*k+50 ≤ m) {i : Fin (m*m)} (hi : i ∈ arcInputs m) :
    Fintype.card (Perm (Fin m)) ≤ 5 * (hits k i).card := by
  let N := Fintype.card (Perm (Fin m))
  have hsum : (∑ j : Fin (m*m), (hits k j).card) = N * (rectangle m k).card := by
    simp only [hits,card_filter]
    rw [sum_comm]
    have he (ρ : Perm (Fin m)) : (∑ j : Fin (m*m),
        if relabel ρ j ∈ rectangle m k then 1 else 0) = (rectangle m k).card := by
      rw [Equiv.sum_comp (relabel ρ) (fun j => if j ∈ rectangle m k then 1 else 0)]
      simp
    simp only [he,sum_const,card_univ,smul_eq_mul,N]
  have h := sum_le_card_nsmul univ (fun j : Fin (m*m) => (hits k j).card) (hits k i).card
    (fun j _ => hits_le hi j k)
  rw [hsum,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have hpos : 0 < m := by omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hpos hpos)
  have h' := Nat.mul_le_mul_left N (card_rectangle hm).1
  rw [Nat.mul_left_comm N 5] at h'
  have h'' := h'.trans (Nat.mul_le_mul_left 5 h)
  rw [Nat.mul_comm N (m*m),Nat.mul_left_comm 5 (m*m)] at h''
  exact h''

theorem many_candidates (hm : 60*k+50 ≤ m) {D : Finset (Fin (m*m))} (hd : D ⊆ arcInputs m) :
    ∃ ρ : Perm (Fin m), D.card ≤ 5 * (D.filter fun i => relabel ρ i ∈ rectangle m k).card := by
  have h : (∑ _ : Perm (Fin m), D.card) ≤
      ∑ ρ : Perm (Fin m), 5 * (D.filter fun i => relabel ρ i ∈ rectangle m k).card := by
    have hh := sum_le_sum (s := D) (fun i hi => frequency hm (hd hi))
    simp only [hits,← mul_sum,card_filter] at hh ⊢
    rw [sum_comm] at hh
    simpa only [sum_const,card_univ,smul_eq_mul,Nat.mul_comm D.card] using hh
  obtain ⟨ρ,_,hρ⟩ := exists_le_of_sum_le univ_nonempty h
  exact ⟨ρ,hρ⟩

theorem relabeled_resilience (hm : 60*k+50 ≤ m) (ρ : Perm (Fin m))
    {S : Finset (Fin (m*m))} (hs : S.image (relabel ρ) ⊆ rectangle m k) (z : BitString (m*m)) :
    ∃ E, E.card + S.card = (freeArcs m (2*k)).card ∧
      ZeroResilient (Elimination.restrict (directedHamiltonian m) S z) E k := by
  let e := relabel ρ
  have hr := rectangle_survives hm hs (z ∘ e.symm)
  have he : ∀ x, Elimination.restrict (directedHamiltonian m) (S.image e) (z ∘ e.symm)
      (x ∘ e.symm) = Elimination.restrict (directedHamiltonian m) S z x := by
    intro x
    rw [Elimination.restrict,mix_transport,invariant]
    rfl
  refine ⟨_,?_,hr.transport e he⟩
  rw [card_image_of_injective _ e.symm.injective,← card_image_of_injective S e.injective]
  exact card_sdiff_add_card_eq_card (hs.trans (rectangle_subset _ _))

end Backbone
end QGCT.Quantum
