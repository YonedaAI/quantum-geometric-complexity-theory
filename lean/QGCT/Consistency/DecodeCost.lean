module

public import QGCT.Consistency.Wide

/-!
# Sharing all gates before an arbitrary decoder

Only the gates used to compute the visible k bits are counted.
Any output map on those bits is allowed, with no complexity
assumption even at large k.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning.Observer

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}

variable {O : Finset (Bit n)} {T : Finset (Node n)}


def fields (G : BitString n → BitString k) : Finset (Bit n) :=
  univ.image fun j x => G x j

theorem width (G : BitString n → BitString k) : (fields G).card ≤ k :=
  card_image_le.trans_eq (by simp)

theorem determines {G : BitString n → BitString k} (h : ∀ x y, G x = G y → f x = f y) :
    Sees (fields G) f := fun x y he => h x y (funext fun j =>
      he _ (mem_image_of_mem (fun j x => G x j) (mem_univ j)))

theorem decoded {G : BitString n → BitString k}
    (h : ∀ x y, G x = G y → f x = f y) (hp : Rich f A)
    (hs : Survives f A r) (hn : 2 ≤ A.card) :
    (2*rate r+1)*A.card ≤ rate r * complexity interpretation G + (2*rate r+1)*k := by
  obtain ⟨c,hc,hm⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := G)
  have hf : ∀ v ∈ fields G, v ∈ available interpretation c.program := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    exact ⟨c.outputs i,funext fun x => congrFun (hc x) i⟩
  rw [←hm]
  exact (program c.program hf (determines h) hp hs hn).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (spent_le _)) (Nat.mul_le_mul_left _ (width _)))

theorem improved (hp : Rich f A) (hs : Survives f A r) (hn : 2 ≤ A.card) :
    (2*rate r+1)*A.card ≤ rate r * complexity interpretation (single f) + (2*rate r+1) :=
  (decoded (G := single f) (fun x y h => congrFun h 0) hp hs hn).trans_eq
    (by rw [mul_one])

end QGCT.Consistency.Pruning.Observer
