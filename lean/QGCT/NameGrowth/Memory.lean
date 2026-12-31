module

public import QGCT.NameGrowth.Colors
public import QGCT.NameGrowth.States

/-!
# A classical label followed by a quantum register

The encoder selects a block and prepares a state in it. Both depend on
the item, never on the later query. The receiver can choose a separate
two-outcome measurement for every label and query. The cost is the sum
of block dimensions, so a classical label is not free.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical RealInnerProductSpace ComplexOrder

namespace QGCT.NameGrowth

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

theorem memory_bound [Nonempty J] (z : J → I → ℝ)
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    (label : I → K) (D : K → Type*) [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)]
    (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
    (P : J → ∀ k, Matrix (D k) (D k) ℂ)
    (hρ : ∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1)
    (hP : ∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef)
    {b : ℝ} (hb : 0 ≤ b)
    (h : b * Fintype.card I * Fintype.card J ≤
      ∑ j, ∑ i, z j i * (2 * (ρ i * P j (label i)).trace.re - 1)) :
    b^2 * Fintype.card I ≤ (∑ k, Fintype.card (D k) : ℕ) := by
  rw [Nat.cast_sum]
  refine colored_bound (E:=fun k => EuclideanSpace ℂ (D k × D k)) z label
    (fun i => vec (ρ i)) (fun j k => vec (2 * P j k - 1))
    (fun _ => Nat.cast_nonneg _) hz
    (fun i => state_norm (hρ i).1 (hρ i).2)
    (fun j k => effect_norm (hP j k).1 (hP j k).2) hb ?_
  refine h.trans_eq (sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_)
  rw [effect_inner (hρ i).1 (hρ i).2]

/-- Total dimensions attainable at a prescribed mean signed response.
The alphabets are finite and the register size may depend on the label. -/
def costs (z : J → I → ℝ) (b : ℝ) : Set ℕ :=
  {n | ∃ (A : Type) (_ : Fintype A) (label : I → A) (D : A → Type)
      (_ : ∀ k, Fintype (D k)) (_ : ∀ k, DecidableEq (D k))
      (ρ : ∀ i, Matrix (D (label i)) (D (label i)) ℂ)
      (P : J → ∀ k, Matrix (D k) (D k) ℂ),
    (∀ i, (ρ i).PosSemidef ∧ (ρ i).trace = 1) ∧
    (∀ j k, (P j k).PosSemidef ∧ (1 - P j k).PosSemidef) ∧
    b * Fintype.card I * Fintype.card J ≤
      ∑ j, ∑ i, z j i * (2 * (ρ i * P j (label i)).trace.re - 1) ∧
    n = ∑ k, Fintype.card (D k)}

theorem cost_lower [Nonempty J] {z : J → I → ℝ}
    (hz : ∀ i i', ∑ j, z j i * z j i' = if i = i' then (Fintype.card J : ℝ) else 0)
    {b : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : n ∈ costs z b) :
    b^2 * Fintype.card I ≤ (n : ℝ) := by
  obtain ⟨A,inst,l,D,hf,hd,ρ,P,hρ,hP,h,rfl⟩ := hn
  exact memory_bound z hz l D ρ P hρ hP hb h

end QGCT.NameGrowth
