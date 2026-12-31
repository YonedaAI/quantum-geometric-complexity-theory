module

public import QGCT.Circle.Norm
public import QGCT.Periodic.Spectrum

/-!
# Divisibility of a finite-order trace by its dimension

A normalized trace in the open unit disk cannot be a nonzero
algebraic integer. The key bound holds at every complex embedding.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

open IntermediateField Module

variable {W : Type*} [Fintype W] [DecidableEq W] {A : Matrix W W ℂ} {t : ℂ}

def Returns (A : Matrix W W ℂ) := ∃ n : ℕ, 0 < n ∧ A ^ n = 1

theorem frequencies (h : Returns A) :
    ∃ (n : ℕ) (z : W → ℂ), 0 < n ∧ (∀ i, z i ^ n = 1) ∧ A.trace = ∑ i, z i := by
  obtain ⟨n,hn,ha⟩ := h
  obtain ⟨z,hz,he⟩ := Periodic.spectrum hn.ne' ha
  exact ⟨n,z,hn,hz,by simpa using he 1⟩

theorem integral (h : Returns A) : IsIntegral ℤ A.trace := by
  obtain ⟨n,z,hn,hz,he⟩ := frequencies h
  rw [he]
  exact IsIntegral.sum _ fun i _ => IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one)

omit [DecidableEq W] in
theorem barycenter [Nonempty W] {n : ℕ} (hn : 0 < n) (z : W → ℂ)
    (hz : ∀ i, z i ^ n = 1) (ht : (Fintype.card W : ℂ) * t = ∑ i, z i)
    (hi : IsIntegral ℤ t) (hs : ‖t‖ < 1) : t = 0 := by
  by_contra hne
  let K := IntermediateField.adjoin ℚ (Set.range z)
  have : Finite (Set.range z) := (Set.finite_range z).to_subtype
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i,rfl⟩
    exact IsIntegral.of_pow hn (by rw [hz]; exact isIntegral_one))
  let w : W → K := fun i => ⟨z i,subset_adjoin ℚ _ (Set.mem_range_self i)⟩
  have hw (i) : w i ^ n = 1 := Subtype.ext (hz i)
  let c : K := (∑ i, w i) / Fintype.card W
  have hc : K.val c = t := by
    unfold c
    rw [map_div₀,map_sum,map_natCast]
    change (∑ i, z i) / Fintype.card W = t
    rw [← ht,mul_div_cancel_left₀ _ (by positivity)]
  have hi' : IsIntegral ℤ c := (isIntegral_algebraMap_iff (B := ℂ)).mp (by
    change IsIntegral ℤ (K.val c)
    rwa [hc])
  have hn' : c ≠ 0 := fun he => hne (by rw [← hc,he,map_zero])
  obtain ⟨σ,hσ⟩ := QGCT.Circle.expanding hi' hn' K.val (hc.symm ▸ hs)
  have hu (i) : ‖σ (w i)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hw,map_one]) hn.ne'
  apply hσ.not_ge
  unfold c
  rw [map_div₀,map_natCast,map_sum,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),
    one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp [hu]

theorem obstruction [Nonempty W] (h : Returns A) (ht : A.trace = (Fintype.card W : ℂ) * t)
    (hi : IsIntegral ℤ t) (hs : ‖t‖ < 1) : t = 0 := by
  obtain ⟨n,z,hn,hz,he⟩ := frequencies h
  exact barycenter hn z hz (ht.symm.trans he) hi hs

end QGCT.Torsion
