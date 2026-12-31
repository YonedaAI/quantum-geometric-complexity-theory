module

public import QGCT.Catalog.Words

/-!
# A quadratic alphabet of one-gate requests

The diagonal of an ordered pair names a negation. The two strict triangles
name AND and OR respectively. Together with the two constants this yields
`m² + 2` distinct one-gate requests, none already available as an input.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Single

def pair (i j : Fin m) : BooleanFunction m :=
  if i = j then fun x => !x i else if i < j then fun x => x i && x j else fun x => x i || x j

def value : Bool ⊕ (Fin m × Fin m) → BooleanFunction m
  | .inl b => fun _ => b
  | .inr (i,j) => pair i j

def row (i : Fin m) : BitString m := fun j => decide (j = i)

def col (i : Fin m) : BitString m := fun j => decide (j ≠ i)

theorem unique {i j a b : Fin m} (h : pair i j = pair a b) : i = a ∧ j = b := by
  have h0 := congrFun h (fun _ => false)
  have hi := congrFun h (row i)
  have hj := congrFun h (row j)
  have ha := congrFun h (row a)
  have hb := congrFun h (row b)
  have ci := congrFun h (col i)
  have cj := congrFun h (col j)
  have ca := congrFun h (col a)
  have cb := congrFun h (col b)
  unfold pair at h0 hi hj ha hb ci cj ca cb
  split_ifs at h0 hi hj ha hb ci cj ca cb <;>
    simp [row,col] at h0 hi hj ha hb ci cj ca cb <;> omega

theorem nonconstant (i j : Fin m) (b : Bool) : pair i j ≠ fun _ => b := by
  intro h
  have h0 := congrFun h (fun _ => false)
  have h1 := congrFun h (fun _ => true)
  unfold pair at h0 h1
  split_ifs at h0 h1 <;> simp at h0 h1 <;> simp_all

theorem value_injective : Function.Injective (@value m) := by
  rintro (b|⟨i,j⟩) (c|⟨a,d⟩) h
  · exact congrArg Sum.inl (congrFun h (fun _ => true))
  · exact False.elim (nonconstant a d b h.symm)
  · exact False.elim (nonconstant i j c h)
  exact congrArg Sum.inr (Prod.ext (unique h).1 (unique h).2)

theorem noninput (s : Bool ⊕ Fin m × Fin m) : value s ∉ inputs m := by
  rintro ⟨a,h⟩
  have h0 := congrFun h (fun _ => false)
  have h1 := congrFun h (fun _ => true)
  have hr := congrFun h (row a)
  have hc := congrFun h (col a)
  rcases s with b|⟨i,j⟩
  · simp [value] at h0 h1
    simp_all
  simp only [value,pair] at h0 h1 hr hc
  split_ifs at h0 h1 hr hc <;> simp [row,col] at h0 h1 hr hc <;> omega

theorem synthesize (s : Bool ⊕ Fin m × Fin m) :
    Synthesis interpretation (inputs m) {value s} 1 := by
  have hp (i : Fin m) :
      Synthesis interpretation (inputs m) {fun x => x i} 0 := Synthesis.of_mem ⟨i,rfl⟩
  rcases s with b|⟨i,j⟩
  · exact Synthesis.const b
  simp only [value,pair]
  split_ifs
  · exact (hp i).not
  · exact (hp i).and (hp j)
  exact (hp i).or (hp j)

end Single

theorem single_lower (m r : ℕ) :
    (m ^ 2 + 2) ^ r ≤ Fintype.card (Peak m r) * r ^ r := by
  have hz : poolCost (inputs m) = 0 := (optimalPrice m).free
  have h := gate_word_lower Single.value_injective Single.noninput Single.synthesize
    (show poolCost (inputs m) + r ≤ r from by rw [hz, Nat.zero_add])
  simpa [Fintype.card_sum, Fintype.card_prod, Nat.pow_two, Nat.add_comm] using h

end QGCT.Catalog
