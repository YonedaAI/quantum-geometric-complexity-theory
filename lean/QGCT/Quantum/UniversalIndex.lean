module

public import QGCT.Quantum.IndexProjection

/-!
# An indexed family on arbitrary selected arcs

Any bounded number of distinct off-diagonal coordinates can store
independent table bits. Other prescribed bits can be held fixed.
The query changes only coordinates in a given large set of arcs.
The selected arcs may have common endpoints or opposite orientations.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Access

variable {n m : ℕ} {J : Type}

/-- Holding the address fixed, only the chosen table coordinates can
change. Holding the table fixed, only L can change. -/
structure Family (f : BooleanFunction n) (ι : J → Fin n)
    (L S : Finset (Fin n)) (z : BitString n) where
  input : (J → Bool) → J → BitString n
  reads : ∀ d j, f (input d j) = d j
  fixed : ∀ d j e, e ∈ S → input d j e = z e
  address : ∀ d j k e, e ∉ L → input d j e = input d k e
  data : ∀ d d' j e, (∀ i, ι i ≠ e) → input d j e = input d' j e

/-- A simultaneous test with up to k selected bits and k other fixed bits. -/
def Testable (f : BooleanFunction n) (E : Finset (Fin n)) (k t : ℕ) : Prop :=
  ∀ {J : Type} [Fintype J] (ι : J → Fin n), Function.Injective ι →
    (∀ j, ι j ∈ E) → Fintype.card J ≤ k →
    ∀ L ⊆ E, t < L.card → ∀ S : Finset (Fin n), (∀ j, ι j ∉ S) → S.card ≤ k →
    ∀ z, Nonempty (Family f ι L S z)

private def endpoints (P : Finset (Fin (m*m))) : Finset (Fin m) :=
  P.image (fun e => (finProdFinEquiv.symm e).1) ∪
    P.image (fun e => (finProdFinEquiv.symm e).2)

private lemma endpoint_bound (P : Finset (Fin (m*m))) :
    (endpoints P).card ≤ 2*P.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

private lemma internal {P : Finset (Fin (m*m))} {i j : Fin m} (h : edge i j ∈ P) :
    i ∈ endpoints P ∧ j ∈ endpoints P := by
  constructor
  · exact mem_union_left _ (mem_image.mpr ⟨_,h,by simp only [edge,Equiv.symm_apply_apply]⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,h,by simp only [edge,Equiv.symm_apply_apply]⟩)

theorem hamiltonian_testable {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {E : Finset (Fin (m*m))} (he : E ⊆ arcInputs m) :
    Testable (directedHamiltonian m) E k (threshold m (8*k) p) := by
  classical
  intro J _ ι hinj hι hcard L hL ht S hs hS z
  let P := univ.image ι ∪ S
  let X := endpoints P
  have hX : 2*X.card ≤ 8*k := by
    have hc : P.card ≤ k+k :=
      (card_union_le _ _).trans (Nat.add_le_add
        (card_image_le.trans ((card_univ (α := J)).le.trans hcard)) hS)
    have h := endpoint_bound P
    unfold X
    omega
  obtain ⟨R⟩ := routes_exist (by omega) hp hX (hL.trans he) ht
  obtain ⟨σ,hσ,hseg⟩ := R.build
  have hpoints (j : J) : ∃ a b : ↥X, ι j = edge a.val b.val ∧ a.val ≠ b.val := by
    obtain ⟨⟨u,v⟩,hu,h⟩ := mem_image.mp (he (hι j))
    have hmem : edge u v ∈ P :=
      mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
    exact ⟨⟨u,(internal hmem).1⟩,⟨v,(internal hmem).2⟩,h.symm,(mem_activeArcs.mp hu).1⟩
  choose a b hab hne using hpoints
  let x (d : J → Bool) (e : Fin (m*m)) := if h : ∃ j, ι j = e then d h.choose else z e
  refine ⟨⟨fun d j => R.query σ (x d) (a j) (b j),?_,?_,?_,?_⟩⟩
  · intro d j
    rw [R.project hσ hseg _ _ _ (hne j),← hab j]
    have h : ∃ i, ι i = ι j := ⟨j,rfl⟩
    simp only [x,dite_eq_left h,hinj h.choose_spec]
  · intro d j e he
    obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective e
    have hmem : edge u v ∈ P := mem_union_right _ he
    have hn : ¬∃ l, ι l = edge u v := by
      rintro ⟨l,h⟩
      exact hs l (h.symm ▸ (show edge u v ∈ S from he))
    exact (R.fixed (x d) (a j) (b j) (internal hmem).1 (internal hmem).2).trans
      (dite_eq_right hn)
  · intro d j k e he
    exact (R.outside _ _ _ he).trans (R.outside _ _ _ he).symm
  · intro d d' j e h
    have hx : x d e = x d' e := by simp [x,h]
    simp only [Routes.query,Routes.background,hx]

end QGCT.Quantum.Access
