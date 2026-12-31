module

public import QGCT.Quantum.RoutingProjection

/-!
# The exact worst-case pin threshold for directed Hamiltonicity

Up to m−3 arbitrary pins leave every remaining nonloop bit essential.
With m−2 pins a fixed row can force a prescribed incoming edge. The
lower bound holds even for intermediate predicates separating tours
from graphs without a supported permutation.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

open QGCT.Quantum.Switch
open Cslib.ForMathlib.Equiv.Perm (matrixBits matrixBits_finProdFinEquiv)

variable {m : ℕ} {R S : Finset (Fin (m*m))} {a b p q : Fin m} {e : Fin (m*m)}
  {x y z : BitString (m*m)}

theorem Separates.resilient {k : ℕ} {f : BooleanFunction (m*m)} (h : Separates f)
    (hk : k + 3 ≤ m) : Resilient f (arcInputs m) k := by
  intro e hi R hn hc z
  let S := insert e R
  obtain ⟨π,hπ⟩ := full (S:=S) (by unfold S;rw [card_insert_of_notMem hn];omega)
    (mem_insert_self _ _) hi
  let x := Function.update z e true
  let y := Function.update z e false
  refine ⟨mix S x (matrixBits π),mix S y (matrixBits π),?_,?_,?_⟩
  · intro j hj
    have ne := ne_of_mem_of_not_mem hj hn
    simp [mix,S,hj,x,ne]
  · intro j hj
    simp [mix,x,y,hj]
  rw [hπ.read h,hπ.read h]
  simp [x,y]

/-- Restrict every other nonloop outgoing arc at p, leaving only
p → b. This forces the predecessor of b on a spanning cycle. -/
def closedRow (p b : Fin m) := ((univ.erase p).erase b).image (edge p)

lemma row_size (ne : p ≠ b) : (closedRow p b).card = m - 2 := by
  have he : Function.Injective (edge p) := fun _ _ h =>
    congrArg Prod.snd (finProdFinEquiv.injective h)
  rw [closedRow,card_image_of_injective _ he,
    card_erase_of_mem (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega

lemma insensitive (ne : p ≠ b) (na : p ≠ a)
    (hx : ∀ e ∈ closedRow p b, x e = false) (hy : ∀ e, e ≠ edge a b → x e = y e)
    (ht : directedHamiltonian m x = true) : directedHamiltonian m y = true := by
  obtain ⟨ρ,hρ,he⟩ := directedHamiltonian_iff.mp ht
  have hn : (Set.univ : Set (Fin m)).Nontrivial := ⟨p,Set.mem_univ _,b,Set.mem_univ _,ne⟩
  have hb : ρ p = b := by
    by_contra h
    have hp : edge p (ρ p) ∈ closedRow p b := mem_image.mpr
      ⟨ρ p,mem_erase.mpr ⟨h,mem_erase.mpr ⟨hρ.apply_ne hn (Set.mem_univ _),mem_univ _⟩⟩,rfl⟩
    exact Bool.false_ne_true ((hx _ hp).symm.trans (he p))
  refine directedHamiltonian_iff.mpr ⟨ρ,hρ,fun q => (hy _ ?_).symm.trans (he q)⟩
  intro h
  obtain ⟨rfl,hh⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
  exact na (ρ.injective (hb.trans hh.symm))

theorem obstruction (hm : 3 ≤ m) (ne : a ≠ b) :
    ∃ T : Finset (Fin (m*m)), edge a b ∉ T ∧ T.card = m-2 ∧
    ∀ x y : BitString (m*m), (∀ e ∈ T, x e = false) → (∀ e, e ≠ edge a b → x e = y e) →
      directedHamiltonian m x = directedHamiltonian m y := by
  obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card
    (s:=({a,b} : Finset _)) (t:=univ) (by rw [card_pair ne,card_univ,Fintype.card_fin];omega)
  simp only [mem_insert,mem_singleton,not_or] at hp
  have hn : edge a b ∉ closedRow p b := by
    intro h
    obtain ⟨q,_,he⟩ := mem_image.mp h
    exact hp.1 (Prod.mk.inj (finProdFinEquiv.injective he)).1
  refine ⟨closedRow p b,hn,row_size hp.2,fun x y hx hy => Bool.eq_iff_iff.mpr
    ⟨insensitive hp.2 hp.1 hx hy,insensitive hp.2 hp.1 ?_ (fun e h => (hy e h).symm)⟩⟩
  exact fun e he => (hy e (ne_of_mem_of_not_mem he hn)).symm.trans (hx _ he)

theorem threshold (hm : 3 ≤ m) (k : ℕ) :
    Resilient (directedHamiltonian m) (arcInputs m) k ↔ k+3 ≤ m := by
  refine ⟨fun h => ?_,(separates m).resilient⟩
  by_contra hn
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have ne : a ≠ b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have he : edge a b ∈ arcInputs m :=
    mem_image.mpr ⟨(a,b),mem_activeArcs.mpr ⟨ne,mem_univ _⟩,rfl⟩
  obtain ⟨R,hr,hc,ht⟩ := obstruction hm ne
  obtain ⟨x,y,hx,hy,hf⟩ := h _ he R hr (by omega) (fun _ => false)
  exact hf (ht x y hx hy)

end QGCT.Quantum.Routing
