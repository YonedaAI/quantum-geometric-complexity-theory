module

public import QGCT.Quantum.SatConditionalInformation

/-!
# An exact weighted split for arbitrary symmetric pair graphs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatConditional

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type} {ρ : BitString n → K}
/-- A signed pair witness. Positivity of entries is unnecessary in the
entropy proof. The leaf rectangle estimate is the only capacity test. -/
structure Witness (W : BitString n → BitString n → ℝ) (p : BitString n → ℝ) : Prop where
  symmetric : ∀ x y, W x y = W y x
  leaf : LeafBound W p

lemma scaled_witness (hw : Capacity W) (p : BitString n → ℝ) : Witness (scaleBy W p) p :=
  ⟨fun x y => by rw [scaleBy,scaleBy,hw.symmetric x y,mul_comm (p x)],
    SatNeighbor.leaf hw.positive hw.symmetric hw.limit p⟩

def changed (W : BitString n → BitString n → ℝ) (ρ : BitString n → K)
    (A : Finset (BitString n)) :=
  rectangle (fun x y => if ρ x ≠ ρ y then W x y else 0) A A

lemma rectangle_join (W : BitString n → BitString n → ℝ) (hd : Disjoint A B) :
    rectangle W (A ∪ B) (A ∪ B) =
      rectangle W A A + rectangle W B B + rectangle W A B + rectangle W B A := by
  simp only [rectangle,sum_union hd,sum_add_distrib]
  ring

lemma changed_join (hs : ∀ x y, W x y = W y x) (hd : Disjoint A B)
    (ht : ∀ x ∈ A, ∀ y ∈ B, ρ x ≠ ρ y) :
    changed W ρ (A ∪ B) = changed W ρ A + changed W ρ B + 2 * rectangle W A B := by
  let V := fun x y => if ρ x ≠ ρ y then W x y else 0
  have h₁ : rectangle V A B = rectangle W A B := sum_congr rfl fun x hx =>
    sum_congr rfl fun y hy => ite_eq_left (ht x hx y hy)
  have h₂ : rectangle V B A = rectangle W B A := sum_congr rfl fun y hy =>
    sum_congr rfl fun x hx => ite_eq_left (ht x hx y hy).symm
  unfold changed
  rw [rectangle_join V hd,h₁,h₂,rectangle_swap hs B A,two_mul,add_assoc]

def Balance (W : BitString n → BitString n → ℝ) (p : BitString n → ℝ)
    (ρ : BitString n → K) (A : Finset (BitString n)) (k : ℕ) :=
  changed W ρ A ^ 2 ≤ k * energy p A * information p ρ A

lemma join (hs : ∀ x y, W x y = W y x) (hd : Disjoint A B)
    (ht : ∀ x ∈ A, ∀ y ∈ B, ρ x ≠ ρ y)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : changed W ρ A ^ 2 ≤ a * information p ρ A)
    (hy : changed W ρ B ^ 2 ≤ b * information p ρ B)
    (hc : Certified W p A B M) :
    changed W ρ (A ∪ B) ^ 2 ≤
      (a + b + M * energy p (A ∪ B)) * information p ρ (A ∪ B) := by
  have h₁ := energy_nonneg p A
  have h₂ := energy_nonneg p B
  have h₃ := information_nonneg p ρ A
  have h₄ := information_nonneg p ρ B
  have ht₀ := sq_add ha hb h₃ h₄ hx hy
  have ht₁ : (2 * rectangle W A B) ^ 2 ≤
      M * (energy p A + energy p B) * binary (energy p A) (energy p B) := by
    unfold Certified at hc
    nlinarith only [hc,mul_le_mul_of_nonneg_left (binary_lower h₁ h₂) (Nat.cast_nonneg (α:=ℝ) M)]
  rw [changed_join hs hd ht,information_split _ hd ht,energy_join _ hd]
  exact sq_add (add_nonneg ha hb) (mul_nonneg (Nat.cast_nonneg _) (add_nonneg h₁ h₂))
    (add_nonneg h₃ h₄) (binary_nonneg h₁ h₂) ht₀ ht₁

end QGCT.Quantum.SatConditional
