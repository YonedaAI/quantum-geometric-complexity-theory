module

public import QGCT.Gap.TupleSquareGate

/-!
# The minimum over larger pools capped by r²

The choice below the cap has strictly fewer than r helpers.
A legal gate insertion is therefore an admissible extension
of a minimizing pool.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


def Offers (E H : Pool n) (f : Code n → BooleanFunction n) (r : ℕ) (U : Pool n) (a : ℕ) :=
  a = r^2 ∨ ∃ V, U ⊆ V ∧ tally H V ≤ r ∧ raw E H f r V = a

theorem exists_offer (E H : Pool n) (f : Code n → BooleanFunction n) (r : ℕ) (U : Pool n) :
    ∃ a, Offers E H f r U a := ⟨_,Or.inl rfl⟩

def value (E H : Pool n) (f : Code n → BooleanFunction n) (r : ℕ) (U : Pool n) :=
  Nat.find (exists_offer E H f r U)

theorem cap (E H : Pool n) (f : Code n → BooleanFunction n) (r : ℕ) (U : Pool n) :
    value E H f r U ≤ r^2 :=
  Nat.find_min' (exists_offer E H f r U) (Or.inl rfl)

theorem upper (E : Pool n) (f : Code n → BooleanFunction n) (h : U ⊆ V) (hv : tally H V ≤ r) :
    value E H f r U ≤ raw E H f r V :=
  Nat.find_min' (exists_offer E H f r U) (Or.inr ⟨_,h,hv,rfl⟩)

theorem attain (ha : value E H f r U < r^2) :
    ∃ V, U ⊆ V ∧ tally H V < r ∧ raw E H f r V = value E H f r U := by
  obtain ⟨V,hv,hh,he⟩ := (Nat.find_spec (exists_offer E H f r U)).resolve_left ha.ne
  refine ⟨V,hv,lt_of_le_of_ne hh ?_,he⟩
  intro hc
  change raw E H f r V = value E H f r U at he
  have hm := raw_lower E f hh
  rw [hc,Nat.sub_self] at hm
  simp only [Nat.zero_pow (by decide : 0 < 2),Nat.add_zero] at hm
  omega

theorem increasing (E H : Pool n) (f : Code n → BooleanFunction n) (r : ℕ) :
    Monotone (value E H f r) := by
  intro U V h
  by_cases hv : value E H f r V < r^2
  · obtain ⟨W,hw,hh,he⟩ := attain hv
    exact (upper E f (h.trans hw) hh.le).trans_eq he
  exact (cap _ _ _ _ _).trans (not_lt.mp hv)

theorem lower (ht : E ⊆ U) (H : Pool n) (f : Code n → BooleanFunction n) (r : ℕ) :
    min (r^2) (2*E.ncard) ≤ value E H f r U := by
  by_cases hu : value E H f r U < r^2
  · obtain ⟨V,hv,hh,he⟩ := attain hu
    exact (min_le_right _ _).trans (by
      rw [← he,← Terminal.exact_count (ht.trans hv)]
      exact raw_final E f hh.le)
  exact (min_le_left _ _).trans (not_lt.mp hu)

end Square

end QGCT.Gap.Tuple