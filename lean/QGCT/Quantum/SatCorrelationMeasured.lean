module

public import QGCT.Quantum.SatCorrelationSpectral

/-!
# Spectral bounds for any real vector on the shared-wire interface
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z} [Fintype I]
theorem Residual.measured (hw : Residual W θ h) (hp : ∀ x, 0 ≤ p x)
    (hq : Uniform D θ M T) (hu : D.Public θ T) {δ : ℝ} (hd : 0 ≤ δ)
    (hg : D.Separates T h δ) :
    mass (scaleBy W p) * separation δ ≤ T * (4 * Real.sqrt M * energy p univ) := by
  refine le_trans ?_ (hw.progress hp hq hu)
  rw [← total_const,Process.strain]
  refine total_mono (hw.toCapacity.scaled hp) fun x y hxy => distinguish
    (D.unit_state _ _) (D.unit_state _ _) (D.effect x) hd ?_
  have he := left_ne_zero_of_mul hxy
  have hk := hg x y (hw.opposite _ _ he)
  rw [Process.accept,Process.accept,← hu.test x y (hw.same _ _ he)] at hk
  exact hk

theorem Residual.quantum (hw : Residual W θ h) (p : BitString n → ℝ)
    (hq : Uniform D θ M T) (hu : D.Public θ T) (hg : D.Decides T h) :
    quotient W p ^ 2 ≤ 36^2 * T^2 * (M:ℝ) := by
  have hx := hw.measured (p:=fun x => |p x|) (fun _ => abs_nonneg _) hq hu
    (by norm_num) hg.separates
  have ha := compare_abs hw.toCapacity p
  rw [mul_comm] at hx
  have hh := (mul_le_mul separation_third ha (abs_nonneg _) (separation_nonneg _)).trans hx
  have he : energy (fun x => |p x|) univ = energy p univ := by simp [energy]
  rw [he] at hh
  have hu : |mass (scaleBy W p)| ≤ 36 * T * Real.sqrt M * energy p univ := by
    linarith only [hh]
  rcases (energy_nonneg p univ).eq_or_lt with he|he
  · simp [quotient,← he]; positivity
  rw [quotient,div_pow,div_le_iff₀ (by positivity : 0 < energy p univ ^ 2)]
  have hs := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rwa [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hs

omit [Fintype I] in
lemma access_uniform (hp : Projection e) (ha : Access D C e R T)
    (hm : ∀ w, debit C e R w ≤ M) : Uniform D (record C e R) M T := by
  intro t ht a i
  obtain ⟨s,hs⟩ := ha.wires t ht a
  obtain ⟨F,hF,hx⟩ := wire_offer hp s i
  exact ⟨F,hF.trans (hm _),fun x h => (hx x h).trans (hs x).symm⟩

omit [Fintype I] in
/-- Fully shared preprocessing and arbitrarily entangled coherent probes.
The bound tests all residual pair graphs and all real vectors at once.
The output of the DAG itself need not be available as a free control. -/
theorem wires (hp : Projection e) (hs : signals C ⊆ R)
    (ha : Access D C e R T) (hg : D.Decides T h)
    (hw : Residual W (record C e R) h) (p : BitString n → ℝ) :
    quotient W p ^ 2 ≤ 36^2 * T^2 * (max 1 (reads C e) : ℕ) :=
  hw.quantum p (access_uniform hp ha (shared_price hs)) ha.publicControl hg

end QGCT.Quantum.SatCorrelation
