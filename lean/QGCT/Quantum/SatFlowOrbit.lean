module

public import QGCT.Quantum.SatFlowFamily

/-!
# A common order symmetry of all dictionary restrictions
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {d : BitString (Span b) → BitString L} {f : Dictionary b}
    {u v' : BitString (Count b)}

abbrev Inventory (b : ℕ) := Sym (BitString b) (Rows b)

def inventory (u : BitString (Count b)) : Inventory b :=
  Sym.mk (List.ofFn (fun i : Fin (Rows b) => row u i)) (by simp)

lemma inventory_eq :
    inventory u = inventory v' ↔
      (List.ofFn (fun i : Fin (Rows b) => row u i)).Perm
        (List.ofFn (fun i : Fin (Rows b) => row v' i)) :=
  Subtype.ext_iff.trans Multiset.coe_eq_coe

lemma inventory_bound (b : ℕ) : Fintype.card (Inventory b) ≤ 2^(2*Rows b) := by
  unfold Inventory
  rw [Sym.card_sym_eq_choose,SatTrace.words]
  exact (Nat.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) (by unfold Rows;omega))

lemma inventory_entropy (b : ℕ) : entropy (inventory (b:=b)) ≤ 2*(Rows b:ℝ) := by
  simpa using entropy_alphabet (inventory (b:=b)) (inventory_bound b)

/-- Invariance holds simultaneously for all possible dictionaries. -/
lemma same_answers (h : inventory u = inventory v') (f : Dictionary b) :
    lookupParity f u = lookupParity f v' := by
  have he := (List.Perm.map f (inventory_eq.mp h)).sum_eq
  rw [List.map_ofFn,List.map_ofFn,List.sum_ofFn,List.sum_ofFn] at he
  simp only [lookupParity,parity,parityOn_eq_sum,chosen]
  exact he

lemma Specializes.invariant (hs : Specializes b d) (h : inventory u = inventory v') :
    ∀ f, Prefix.sat.language.slice L (bind d f u) = Prefix.sat.language.slice L (bind d f v') :=
  fun f => (hs f u).trans ((same_answers h f).trans (hs f v').symm)

def sharedRecord (C : Circuit signature L 1) (d : BitString (Span b) → BitString L)
    (f : Dictionary b) := record C (bind d f) (roots C)

/-- Average Shannon entropy in bits within each row-permutation orbit,
weighted by its uniform input probability. -/
def orderInfo (C : Circuit signature L 1) (d : BitString (Span b) → BitString L)
    (f : Dictionary b) := conditional (sharedRecord C d f) inventory

lemma hard_entropy (hp : Projection d) (hs : Specializes b d) (hc : ComputesSAT C)
    (hf : f ∈ hard b) :
    (Count b:ℝ)^2 ≤ 4 * reads C (bind d f) * entropy (sharedRecord C d f) := by
  have he := gate_entropy (hp.bind f) C
  rw [hs.response hc] at he
  have h := pow_le_pow_left₀ (by positivity) (mem_hard.mp hf) 2
  unfold sharedRecord
  nlinarith only [he,h]

theorem order_budget (hp : Projection d) (hs : Specializes b d) (hc : ComputesSAT C)
    (hf : f ∈ hard b) :
    (Count b:ℝ)^2 ≤ 4 * reads C (bind d f) * (2*(Rows b:ℝ) + orderInfo C d f) :=
  (hard_entropy hp hs hc hf).trans (mul_le_mul_of_nonneg_left
    ((information_le _ inventory).trans (add_le_add (inventory_entropy _) le_rfl))
    (by positivity))

theorem order_capacity (hp : Projection d) (hs : Specializes b d) (hc : ComputesSAT C)
    (hf : f ∈ hard b) (hk : orderInfo C d f ≤ k) :
    (Count b)^2 ≤ 4 * (2*C.size+1) * (2*Rows b + k) := by
  have h := (order_budget hp hs hc hf).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl hk) (by positivity))
  have h' : (Count b)^2 ≤ 4 * reads C (bind d f) * (2*Rows b + k) := by exact_mod_cast h
  exact h'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (reads_bound C _)))

end QGCT.Quantum.SatFlow
