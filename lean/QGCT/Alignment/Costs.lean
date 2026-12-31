module

public import QGCT.Alignment.Decision

/-!
# Exact alignment exposes the decision as one public output wire
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Alignment

open Cslib
variable {I : Type*} [LinearOrder I] {o i j : I} {g : I → Bool}

open Circuits Circuits.Boolean Encoding Complexity

variable {m n : ℕ}

theorem first_bit (f : BitString m → Bool) :
    ofLex (route f (root m)) 0 = true ↔ ∃ z, f z = true := by
  constructor
  · intro h
    apply (route_decision f).mp
    intro e
    rw [e] at h
    simp [root] at h
  · intro h
    have hi : ∃ i, guard f i = true :=
      (Phase.count_pos _).mp (by rw [label_count]; exact (Phase.count_pos _).mpr h)
    have hh := (maximum (guard_empty f) hi).1
    exact (Bool.and_eq_true _ _ |>.mp hh).1

variable (D : Description)

/-- This formula avoids the cast from (List.ofFn x).length to n. -/
def sliceTest (x : BitString n) (z : BitString (D.length.eval n)) : Bool :=
  D.check (List.ofFn x, List.ofFn z)

theorem slice_iff (x : BitString n) :
    D.language.slice n x = true ↔ ∃ z, sliceTest D x z = true := by
  rw [Language.slice_eq_true_iff, D.accepts,List.length_ofFn]
  refine ⟨?_,fun ⟨z,hz⟩ => ⟨List.ofFn z,List.length_ofFn,hz⟩⟩
  rintro ⟨w,hw,h⟩
  have payload : ∀ k, w.length = k → ∃ z : BitString k, List.ofFn z = w := by
    rintro _ rfl
    exact ⟨fun i => w[i], List.ofFn_get w⟩
  obtain ⟨z,hz⟩ := payload _ hw
  exact ⟨z,by rwa [sliceTest,hz]⟩

def routing (x : BitString n) : BitString (D.length.eval n+1) :=
  ofLex (route (sliceTest D x) (root _))

theorem decision_wire (n : ℕ) :
    D.language.slice n = fun x => routing D x 0 := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [slice_iff, routing, first_bit]

theorem route_cost (n : ℕ) :
    complexity interpretation (single (D.language.slice n)) ≤
      complexity interpretation (routing (n := n) D) := by
  let sel : Fin 1 → Fin (D.length.eval n+1) := fun _ => 0
  have hb := complexity_comp_le (I := interpretation) (routing (n := n) D) (fun x => x ∘ sel)
  simp only [complexity_wiring, Nat.add_zero] at hb
  rw [decision_wire]
  exact hb

/-- It suffices to match the full witness table at the one root.
The recoding may discard information on every other public label. -/
theorem matching_cost (H : BitString n → BitString (D.length.eval n+1))
    (hH : ∀ x, guard (sliceTest D x) = reference (root _) (guard (sliceTest D x)) (toLex (H x))) :
    complexity interpretation (single (D.language.slice n)) ≤ complexity interpretation H := by
  have he : H = routing D := by
    funext x
    have hj := matches_row (guard_empty (sliceTest D x)) (root _)
    rw [source_root] at hj
    have hh := reference_injective _ _ ((hH x).symm.trans hj)
    exact congrArg ofLex hh
  rw [he]
  exact route_cost D n

theorem price_cost (p : Prices) (n : ℕ) :
    slicePrice p D.language n ≤ complexity interpretation (routing (n := n) D) :=
  ((p n).circuit_bound _).trans (route_cost D n)

theorem if_polynomial (h : PolynomiallyBounded
    (fun n => complexity interpretation (routing (n := n) D))) :
    D.language ∈ PPolyOn encBits :=
  mem_PPolyOn_encBits_iff.mpr (mem_PPoly.mpr (h.mono_of_le (route_cost D)))
end QGCT.Alignment
