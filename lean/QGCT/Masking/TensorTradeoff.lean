module

public import QGCT.Masking.TensorPreservation

/-!
# Sharp simultaneous thresholds for order and position budgets

At width n choose at most 2^O(a(n)+n) fixed pools of at most 2^(n-h(n))
positions. Only entries of one sign tensor of order 2t(n) lying in
a single pool are measured. The three criteria below are jointly
necessary and sufficient for polynomial resource preservation, or
even exact majority reconstruction with polynomially many voters.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Voting Filter Asymptotics

namespace Positions

theorem tensor_reconstruction_iff (a h t : ℕ → ℕ) :
    (∃ P : Pools, Within a h P ∧ TensorReconstruction t P) ↔ Required a h ∧ Scale t := by
  constructor
  · rintro ⟨P,hw,hr⟩
    exact tensor_necessary hw (Or.inl hr.size)
  exact fun hr => hr.1.tensor hr.2

theorem tensor_preservation_iff (a h t : ℕ → ℕ) :
    (∃ P : Pools, Within a h P ∧ (TensorSize t P ∨ TensorPrice t P)) ↔
      Required a h ∧ Scale t := by
  constructor
  · rintro ⟨P,hw,hr⟩
    exact tensor_necessary hw hr
  intro hr
  obtain ⟨P,hw,hp⟩ := hr.1.tensor hr.2
  exact ⟨P,hw,Or.inl hp.size⟩

theorem tensor_tradeoff (a h t : ℕ → ℕ) :
    (∃ P : Pools, Within a h P ∧ TensorSize t P ∧ TensorPrice t P) ↔
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (t n:ℝ)) ∧
      (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => ((2^(n-h n) : ℕ):ℝ)) ∧
      ∃ C : ℕ, ∀ᶠ n in atTop, h n ^ 2 ≤ C * (a n + n) * (Nat.log 2 n+1) := by
  rw [← scale_iff_bigO,← scale_iff_bigO]
  change _ ↔ Scale t ∧ Required a h
  constructor
  · rintro ⟨P,hw,hs,_⟩
    exact (tensor_necessary hw (Or.inl hs)).symm
  rintro ⟨ht,hr⟩
  obtain ⟨P,hw,hp⟩ := hr.tensor ht
  exact ⟨P,hw,hp.size,hp.price⟩

theorem exponential_tensor_iff (h t : ℕ → ℕ) :
    (∃ P : Pools, Exponential h P ∧ (TensorSize t P ∨ TensorPrice t P)) ↔
      Fits h ∧ (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (t n:ℝ)) := by
  rw [← required_zero_iff,← scale_iff_bigO,← tensor_preservation_iff]
  simp only [Exponential,Within,Nat.zero_add]

theorem exponential_tensor_reconstruction_iff (h t : ℕ → ℕ) :
    (∃ P : Pools, Exponential h P ∧ TensorReconstruction t P) ↔
      Fits h ∧ (fun n : ℕ => (n:ℝ) / Real.log n) =O[atTop] (fun n => (t n:ℝ)) := by
  rw [← required_zero_iff,← scale_iff_bigO,← tensor_reconstruction_iff]
  simp only [Exponential,Within,Nat.zero_add]

end Positions

end QGCT.Masking
