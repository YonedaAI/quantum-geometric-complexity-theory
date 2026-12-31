module

public import QGCT.Spans.Ceiling
public import QGCT.Locality.SignatureCost

/-!
# Projection duplication preserves a local price including its gate budget
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def repeatInput (a : Fin n → Fin m) (x : BitString m) : BitString n := x ∘ a

def pullWire (a : Fin n → Fin m) (g : BooleanFunction n) : BooleanFunction m :=
  g ∘ repeatInput a

def pullRow (a : Fin n → Fin m) (r : Row m) : Row n where
  points := r.points.image (repeatInput a)
  value S := r.value (pullWire a '' S)
  mono _ _ h := r.mono (Set.image_mono h)
  agree S f g h := by
    rw [Set.image_insert_eq,Set.image_insert_eq]
    exact r.agree _ fun x hx => h _ (mem_image_of_mem (repeatInput a) hx)

def pullModel (a : Fin n → Fin m) (p : Model m I) : Model n I where
  row i := pullRow a (p.row i)
  step S o v h := by
    simp only [Row.charge,pullRow,Set.image_insert_eq]
    exact p.step (pullWire a '' S) o (fun j => pullWire a (v j))
      (fun j => Set.mem_image_of_mem _ (h j))

theorem pulls_inputs {a : Fin n → Fin m} (ha : Function.Surjective a) :
    pullWire a '' inputs n = inputs m := by
  ext u
  constructor
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨a i,rfl⟩
  rintro ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := ha i
  exact ⟨_,⟨j,rfl⟩,rfl⟩

theorem pulls_nor {a : Fin n → Fin m} (ha : Function.Surjective a) :
    pullWire a (Signs.nor n) = Signs.nor m := by
  funext x
  have hh : repeatInput a x = Signs.origin n ↔ x = Signs.origin m := by
    constructor
    · intro h
      funext i
      obtain ⟨j,rfl⟩ := ha i
      exact congrFun h j
    rintro rfl
    rfl
  simp [pullWire,Signs.nor,hh]

theorem nor_price {a : Fin n → Fin m} (ha : Function.Surjective a) (p : Model m I) :
    (pullModel a p).total univ (inputs n) (Signs.nor n) =
      p.total univ (inputs m) (Signs.nor m) := by
  simp only [Model.total,pullModel,pullRow,Row.charge,Set.image_insert_eq,pulls_inputs ha,
    pulls_nor ha]

theorem at_least (hn : 2^m ≤ n) :
    ∃ p : Model n (Fin (2^m)), (∀ i, (p.row i).points.card ≤ m+2) ∧
      p.total univ (inputs n) (Signs.nor n) = (2:ℝ)^m / 2 := by
  obtain ⟨p,hk,he⟩ := Signs.linear (2^m) m le_rfl
  let : Nonempty (Fin (2^m)) := ⟨⟨0,by positivity⟩⟩
  have ha := Function.invFun_surjective (Fin.castLE_injective hn)
  refine ⟨pullModel (Function.invFun (Fin.castLE hn)) p,
    fun i => card_image_le.trans (hk i),?_⟩
  rw [nor_price ha,he]
  norm_cast

end QGCT.Spans
