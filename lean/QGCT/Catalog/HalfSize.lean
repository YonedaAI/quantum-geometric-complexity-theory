module

public import QGCT.Catalog.Halves

/-!
# The size of the shared base

A function supported on either half is determined by its restriction to
that half. Each side therefore has at most the square root of the total
number of Boolean functions. Including both signs of each input only
adds a linear term.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Halves

variable {A : Pool (m+1)} {f g : BooleanFunction (m+1)} {b : Bool}

theorem side_size (m : ℕ) (b : Bool) : (side m b).ncard ≤ 2 ^ (2 ^ m) := by
  let read (u : side m b) : BooleanFunction m := fun x =>
    u.val (Fin.cons (α := fun _ => Bool) b x)
  have hu : Function.Injective read := by
    intro u v he
    apply Subtype.ext
    funext x
    by_cases hx : x 0 = b
    · have hv := congrFun he (Fin.tail x)
      unfold read at hv
      have hs : Fin.cons (α := fun _ => Bool) b (Fin.tail x) = x := by
        rw [← hx,Fin.cons_self_tail]
      rwa [hs] at hv
    have hz (w : side m b) : w.val x = false :=
      Bool.eq_false_iff.mpr (fun h => hx (w.property x h))
    exact (hz u).trans (hz v).symm
  have hc := Nat.card_le_card_of_injective _ hu
  rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at hc
  simpa [BooleanFunction,BitString] using hc

theorem base_size (m : ℕ) :
    (base m).ncard ≤ 2 * 2^(2^m) + 2*(m+1) := by
  have hneg : (Set.range (fun (i : Fin (m+1)) (x : BitString (m+1)) => !x i)).ncard ≤ m+1 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (Fintype.card_range_le _).trans (Fintype.card_fin _).le
  unfold base
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Nat.add_comm, Nat.two_mul, Nat.two_mul]
  exact Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add
    (side_size m false) (side_size m true))) ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (inputs_card _).le hneg))

theorem interval (m : ℕ) :
    ∃ B : Pool (m+1), B.ncard ≤ 2 * 2^(2^m) + 2*(m+1) ∧ FullInterval B :=
  ⟨base m,base_size m,full m⟩

end Halves

end QGCT.Catalog
