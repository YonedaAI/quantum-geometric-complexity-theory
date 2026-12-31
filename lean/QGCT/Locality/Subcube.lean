module

public import QGCT.Locality.SignatureCost
public import Cslib.Computability.Circuit.Boolean.Shannon

/-!
# Full optimal gate price on a subcube
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

namespace Subcube

variable (e : Fin n → Fin m)

def lift (x : BitString m) : BitString n := x ∘ e

def down (f : BooleanFunction n) : BooleanFunction m := f ∘ lift e

def row : Row n where
  points := univ.image (lift e)
  value S := (optimalPrice m).value (down e '' S)
  mono _ _ h := Nat.cast_le.mpr ((optimalPrice m).mono (Set.image_mono h))
  agree S f g h := by
    have he : down e f = down e g :=
      funext fun x => h _ (mem_image_of_mem _ (mem_univ x))
    rw [Set.image_insert_eq,Set.image_insert_eq,he]

def model : Model n Unit where
  row _ := row e
  step S o v hv := by
    have he : down e (applyGate o v) = applyGate o (down e ∘ v) := rfl
    simp only [Fintype.sum_unique,Row.charge,row,Set.image_insert_eq,he]
    rw [sub_le_iff_le_add']
    exact_mod_cast (optimalPrice m).step (down e '' S) o (down e ∘ v)
      (fun j => Set.mem_image_of_mem _ (hv j))

theorem small (i : Unit) : ((model e).row i).points.card ≤ 2^m := by
  exact card_image_le.trans (by rw [card_univ,Moments.rows])

theorem dominates (f : BooleanFunction n) :
    (size (down e f) : ℝ) ≤ (model e).total univ (inputs n) f := by
  have h : down e '' inputs n ⊆ inputs m := by
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨e i,rfl⟩
  have hz : (optimalPrice m).value (down e '' inputs n) = 0 :=
    Nat.eq_zero_of_le_zero (((optimalPrice m).mono h).trans (optimalPrice m).free.le)
  simp only [Model.total,Fintype.sum_unique,model,Row.charge,row,hz,Nat.cast_zero,
    sub_zero,Nat.cast_le]
  change complexity interpretation (single (down e f)) ≤ _
  rw [← optimalPrice_singleton]
  exact (optimalPrice m).mono (Set.singleton_subset_iff.mpr
    (Set.mem_image_of_mem _ (Set.mem_insert _ _)))

theorem extend (hm : 0 < m) (hn : m ≤ n) (f : BooleanFunction m) :
    ∃ (p : Model n Unit) (g : BooleanFunction n),
      (∀ i, (p.row i).points.card ≤ 2^m) ∧
      (size f : ℝ) ≤ p.total univ (inputs n) g := by
  let a : Fin m → Fin n := Fin.castLE hn
  let b : Fin n → Fin m := fun j => if h : j.val < m then ⟨j.val,h⟩ else ⟨0,hm⟩
  have hb (i : Fin m) : b (a i) = i := by simp [a,b]
  let g : BooleanFunction n := fun x => f (x ∘ a)
  have he : down b g = f := by
    funext x
    change f (fun i => x (b (a i))) = f x
    simp only [hb]
  exact ⟨model b,g,small b,he ▸ dominates b g⟩

end Subcube

end QGCT.Locality
