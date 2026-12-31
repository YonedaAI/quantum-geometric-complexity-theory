module

public import QGCT.Quantum.SelectorProjection

/-!
# Simultaneous indexing with a linear threshold

The k data arcs and k independently fixed coordinates use at most 4k
vertices. More than 80km available off-diagonal coordinates suffice
to install the selectors around them, even when data arcs share vertices.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Access

variable {m : ℕ} {J : Type}

/-- Preserve any prescribed bits inside X as the address varies.
Only two coordinates in L are changed relative to a common background. -/
theorem controlled_table {X : Finset (Fin m)} {L : Finset (Fin (m*m))}
    (hl : L ⊆ arcInputs m) (ht : 20*X.card*m < L.card) :
    ∃ (g : BitString (m*m) → ↥X → ↥X → BitString (m*m)) (u v : ↥X → Fin (m*m)),
      (∀ i, u i ∈ L ∧ v i ∈ L) ∧
      (∀ x i j, i.val ≠ j.val → directedHamiltonian m (g x i j) = x (edge i.val j.val)) ∧
      (∀ x i j p q, p ∈ X → q ∈ X → g x i j (edge p q) = x (edge p q)) ∧
      (∀ x i j i' j' e, e ≠ u i → e ≠ v j → e ≠ u i' → e ≠ v j' → g x i j e = g x i' j' e) ∧
      (∀ x y i j e, x e = y e → g x i j e = g y i j e) := by
  obtain ⟨A⟩ := selectors_exist hl ht
  obtain ⟨σ,hσ,hseg⟩ := A.R.build
  refine ⟨A.graph σ,fun i => edge (A.u i) (A.v i),fun j => edge (A.b j) (A.c j),
    fun i => ⟨A.arc (false,A.aux i),A.arc (true,A.site i)⟩,A.project hσ hseg,
    fun x i j _ _ hp hq => A.fixed x i j hp hq,?_,fun _ _ i j _ h => A.data i j h⟩
  intro x i j i' j' e hi hj hi' hj'
  dsimp only at hi hj hi' hj'
  by_cases hx : A.Extra e <;> simp [Selectors.graph,hx,hi,hj,hi',hj']

theorem matching_testable {k : ℕ} {E : Finset (Fin (m*m))} (he : E ⊆ arcInputs m) :
    Testable (directedHamiltonian m) E k (80*k*m) := by
  classical
  intro J _ ι hinj hι hcard L hL ht S hs hS z
  let P := univ.image ι ∪ S
  let X := P.image (fun e => (finProdFinEquiv.symm e).1) ∪
    P.image (fun e => (finProdFinEquiv.symm e).2)
  have hX : 20*X.card ≤ 80*k := by
    have hc : P.card ≤ k+k :=
      (card_union_le _ _).trans (Nat.add_le_add
        (card_image_le.trans ((card_univ (α := J)).le.trans hcard)) hS)
    have hu : X.card ≤ P.card + P.card :=
      (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    omega
  have internal {i j : Fin m} (h : edge i j ∈ P) : i ∈ X ∧ j ∈ X :=
    ⟨mem_union_left _ (mem_image.mpr ⟨_,h,by simp only [edge,Equiv.symm_apply_apply]⟩),
     mem_union_right _ (mem_image.mpr ⟨_,h,by simp only [edge,Equiv.symm_apply_apply]⟩)⟩
  obtain ⟨g,u,v,hL',hread,hfixed,haddr,hdata⟩ :=
    controlled_table (hL.trans he) ((Nat.mul_le_mul_right m hX).trans_lt ht)
  have hpoints (j : J) : ∃ a b : ↥X, ι j = edge a.val b.val ∧ a.val ≠ b.val := by
    obtain ⟨⟨p,q⟩,hp,h⟩ := mem_image.mp (he (hι j))
    have hmem : edge p q ∈ P :=
      mem_union_left _ (mem_image.mpr ⟨j,mem_univ _,h.symm⟩)
    exact ⟨⟨p,(internal hmem).1⟩,⟨q,(internal hmem).2⟩,h.symm,(mem_activeArcs.mp hp).1⟩
  choose a b hab hne using hpoints
  let x (d : J → Bool) (e : Fin (m*m)) := if h : ∃ j, ι j = e then d h.choose else z e
  refine ⟨⟨fun d j => g (x d) (a j) (b j),?_,?_,?_,?_⟩⟩
  · intro d j
    rw [hread _ _ _ (hne j),← hab j]
    have h : ∃ i, ι i = ι j := ⟨j,rfl⟩
    simp only [x,dite_eq_left h,hinj h.choose_spec]
  · intro d j e he
    obtain ⟨⟨p,q⟩,rfl⟩ := finProdFinEquiv.surjective e
    have hmem : edge p q ∈ P := mem_union_right _ he
    have hn : ¬∃ l, ι l = edge p q := by
      rintro ⟨l,h⟩
      exact hs l (h.symm ▸ (show edge p q ∈ S from he))
    exact (hfixed _ _ _ _ _ (internal hmem).1 (internal hmem).2).trans (dite_eq_right hn)
  · intro d j k e he
    exact haddr _ _ _ _ _ _ (ne_of_mem_of_not_mem (hL' _).1 he).symm
      (ne_of_mem_of_not_mem (hL' _).2 he).symm (ne_of_mem_of_not_mem (hL' _).1 he).symm
      (ne_of_mem_of_not_mem (hL' _).2 he).symm
  · intro d d' j e h
    exact hdata _ _ _ _ _ (by simp [x,h])

end QGCT.Quantum.Access
