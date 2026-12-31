module

public import QGCT.Quantum.BridgeTransfer

/-!
# Readout choices on a small part of the ambient graph

There is a fixed background making the submatrix act as the
three-row projection. Other backgrounds read individual entries.
Each readout is valid for every filling of the square.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch
open QGCT.Quantum.Shield

namespace QGCT.Quantum.Bridge

variable {m : ℕ} {D X Y : Finset (Fin m)} {a v g d b e : Fin m}

def fill (X : Finset (Fin m)) (G : Graph m) (x : BitString (m*m)) : Graph m :=
  fun i j => if i ∈ X ∧ j ∈ X then x (edge i j) = true else G i j

def Menu (D X : Finset (Fin m)) (f : BooleanFunction (m*m)) :=
  ∃ G : Graph m, ∀ x, Spans D (fill X G x) ↔ f x = true

namespace Menu

theorem reduce {f : BooleanFunction (m*m)} (h : Menu D Y f) (hs : X ⊆ Y)
    (z : BitString (m*m)) : Menu D X (fun x => f (splice X x z)) := by
  obtain ⟨G,hG⟩ := h
  refine ⟨fill Y G z,fun x => ?_⟩
  rw [← hG]
  apply Spans.congr
  intro i _ j _
  have hx : i ∈ X ∧ j ∈ X → i ∈ Y ∧ j ∈ Y := fun h => ⟨hs h.1,hs h.2⟩
  simp only [fill,splice,internal_iff]
  grind

theorem triple (hs : X ⊆ D) (ha : a ∈ X) (hv : v ∈ X) (hg : g ∈ X) (hd : d ∈ X)
    (hb : b ∈ X) (he : e ∈ X) (hav : a ≠ v) (hgd : g ≠ d) (hij : (a,v) ≠ (g,d))
    (hf : Fresh a v g d b e) (hm : 2*(X.card+9) ≤ D.card) :
    Menu D X (fun x => ((x (edge a v) && x (edge b e)) || x (edge g d))) := by
  let E := (Fintype.equivFinOfCardEq (Fintype.card_coe D)).symm
  have : Nonempty (Fin D.card) := ⟨⟨0,by omega⟩⟩
  let r := Function.invFun (vertex E)
  have left (i) : r (vertex E i) = i := Function.leftInverse_invFun (vertex_inj E) _
  have right (i) (hi : i ∈ D) : vertex E (r i) = i := by
    obtain ⟨t,rfl⟩ := names E hi
    rw [left]
  let U := X.image r
  have hU {i} (hi : i ∈ X) : r i ∈ U := mem_image_of_mem _ hi
  have mem (i) : i ∈ U ↔ vertex E i ∈ X := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [right _ (hs hx)]
      exact hx
    intro h
    exact mem_image.mpr ⟨_,h,left _⟩
  have sep {i j} (hi : i ∈ X) (hj : j ∈ X) (hne : i ≠ j) : r i ≠ r j :=
    fun h => hne ((right _ (hs hi)).symm.trans ((congrArg (vertex E) h).trans (right _ (hs hj))))
  have heq : (r a,r v) ≠ (r g,r d) := by
    intro h
    have h' := congrArg (Prod.map (vertex E) (vertex E)) h
    exact hij (by simpa [right _ (hs ha),right _ (hs hv),right _ (hs hg),right _ (hs hd)] using h')
  have hf' : Fresh (r a) (r v) (r g) (r d) (r b) (r e) :=
    ⟨sep hb ha hf.ba,sep hb hv hf.bv,sep hb hg hf.bg,sep hb hd hf.bd,
      sep he ha hf.ea,sep he hv hf.ev,sep he hg hf.eg,sep he hd hf.ed,sep hb he hf.be⟩
  have hc : U.card ≤ X.card := card_image_le
  obtain ⟨z,hz⟩ := selector (hU ha) (hU hv) (hU hg) (hU hd) (hU hb) (hU he)
    (sep ha hv hav) (sep hg hd hgd) heq hf' (by omega)
  let G : Graph m := fun i j => z (edge (r i) (r j)) = true
  refine ⟨G,fun x => ?_⟩
  let y (i) :=
    let t := (finProdFinEquiv.symm i : Arc D.card)
    x (edge (vertex E t.1) (vertex E t.2))
  have hxy (i j) : y (edge i j) = x (edge (vertex E i) (vertex E j)) := by simp only [y,edge,Equiv.symm_apply_apply]
  have he' (i j) : fill X G x (vertex E i) (vertex E j) ↔ splice U y z (edge i j) = true := by
    simp only [fill,G,left,splice,internal_iff,mem,hxy]
    split <;> rfl
  rw [transfer E _ _ he',hz,hxy,hxy,hxy]
  rw [right _ (hs ha),right _ (hs hv),right _ (hs hb),right _ (hs he),
    right _ (hs hg),right _ (hs hd)]

theorem single (hs : X ⊆ D) (ha : a ∈ X) (hv : v ∈ X)
    (hav : a ≠ v) (hm : 2*(X.card+12) ≤ D.card) :
    Menu D X (fun x => x (edge a v)) := by
  obtain ⟨d,hd,hx⟩ := exists_mem_notMem_of_card_lt_card (show X.card < D.card by omega)
  obtain ⟨b,hb,hb'⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert d X).card < D.card by have := card_insert_le d X;omega)
  obtain ⟨e,he,he'⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert b (insert d X)).card < D.card by
      have := card_insert_le d X; have := card_insert_le b (insert d X);omega)
  let Y := insert e (insert b (insert d X))
  have hY : X ⊆ Y := (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))
  have hcard : Y.card ≤ X.card+3 := by
    have := card_insert_le d X
    have := card_insert_le b (insert d X)
    have := card_insert_le e (insert b (insert d X))
    unfold Y
    omega
  have hne := ne_of_mem_of_not_mem ha hx
  have hne' := ne_of_mem_of_not_mem hv hx
  simp only [mem_insert,not_or] at hb' he'
  have hf : Fresh a v a d b e := by constructor <;> grind
  have h : Menu D Y (fun x => ((x (edge a v) && x (edge b e)) || x (edge a d))) :=
    triple (insert_subset he (insert_subset hb (insert_subset hd hs))) (hY ha) (hY hv)
      (hY ha) (by simp [Y]) (by simp [Y]) (by simp [Y]) hav hne (by simp [hne']) hf (by omega)
  let z (i : Fin (m*m)) := decide (i = edge b e)
  have hh : (fun x => ((splice X x z (edge a v) && splice X x z (edge b e)) ||
      splice X x z (edge a d))) = (fun x => x (edge a v)) := by
    funext x
    have hab : a ≠ b := ne_of_mem_of_not_mem ha hb'.2
    simp [splice,ha,hv,hx,hb'.2,z,edge,hab]
  rw [← hh]
  exact h.reduce hY z

end Menu
end QGCT.Quantum.Bridge
