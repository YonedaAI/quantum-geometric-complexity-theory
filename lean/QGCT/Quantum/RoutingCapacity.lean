module

public import QGCT.Quantum.RoutingLimit
public import QGCT.Quantum.ForwardIndex

/-!
# Universal and extremal table sizes

Every set up to the universal bound works. Larger sets may also work, depending on their positions. Forward arcs on a large subtournament provide an explicit density approaching one half.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing


open QGCT.Quantum.Switch QGCT.Quantum.Backbone
open Cslib.ForMathlib.Equiv.Perm (matrixBits)

variable {m : ℕ} {S : Finset (Fin (m*m))} {f : BooleanFunction (m*m)}

theorem guaranteed (h : Separates f) (hs : S ⊆ arcInputs m) (hc : S.card+2 ≤ m) :
    Table S f := by
  intro e he
  obtain ⟨π,hπ⟩ := full hc he (hs he)
  exact ⟨matrixBits π,hπ.read h⟩

/-- Every set of nonloops of size at most k works exactly up to k=m−2. -/
theorem universal (hm : 3 ≤ m) (k : ℕ) :
    (∀ S ⊆ arcInputs m, S.card ≤ k → Table S (directedHamiltonian m)) ↔ k+2 ≤ m := by
  refine ⟨fun h => ?_, fun hk _ hs hc => guaranteed (separates m) hs (by omega)⟩
  by_contra hn
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let p : Fin m := ⟨2,by omega⟩
  have ab : a ≠ b := fun e => Nat.zero_ne_one (congrArg Fin.val e)
  have pa : p ≠ a := fun e => by have : 2 = 0 := congrArg Fin.val e;omega
  have pb : p ≠ b := fun e => by have : 2 = 1 := congrArg Fin.val e;omega
  let R := closedRow p b
  let S := insert (edge a b) R
  have her : edge a b ∉ R := by
    intro e
    obtain ⟨q,_,he⟩ := mem_image.mp e
    exact pa (Prod.mk.inj (finProdFinEquiv.injective he)).1
  have hs : S ⊆ arcInputs m := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hr
    · exact mem_image.mpr ⟨(a,b),mem_activeArcs.mpr ⟨ab,mem_univ _⟩,rfl⟩
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hr
    have hpq : p ≠ q := ((mem_erase.mp (mem_erase.mp hq).2).1).symm
    exact mem_image.mpr ⟨(p,q),mem_activeArcs.mpr ⟨hpq,mem_univ _⟩,rfl⟩
  have hc : S.card ≤ k := by
    unfold S
    rw [card_insert_of_notMem her]
    unfold R
    rw [row_size pb]
    omega
  obtain ⟨z,hz⟩ := h S hs hc _ (mem_insert_self _ _)
  let x := fun i => decide (i = edge a b)
  let y := fun _ : Fin (m*m) => false
  have he : directedHamiltonian m (mix S y z) = true := by
    refine insensitive (x := mix S x z) pb pa ?_ ?_ ?_
    · intro i hi
      have ne := ne_of_mem_of_not_mem hi her
      simp [mix,S,x,hi,ne,R]
    · intro i ne
      simp [mix,x,y,ne]
    rw [hz]
    simp [x]
  rw [hz] at he
  exact Bool.false_ne_true he

/-- Carefully chosen sets can be quadratic despite the linear universal bound. -/
theorem attainable (hm : 4 < m) :
    ∃ S : Finset (Fin (m*m)), Table S (directedHamiltonian m) ∧
      2*S.card = (m-4)*(m-5) := by
  refine ⟨forward m 0,?_,forward_card (k := 0) hm⟩
  intro e he
  obtain ⟨z,_,hz⟩ := forward_selector hm he
  exact ⟨z,hz⟩

end QGCT.Quantum.Routing
