module

public import QGCT.Quantum.SatCorrelationChannels

/-!
# Cancellation forbids any weighted quantum advantage
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatCorrelation

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor
open scoped Classical BigOperators ComplexConjugate

variable {n L k m j T : ℕ} {I : Type} {θ : BitString n → I}
    {f g w : BitString n → ℂ}
variable {A Z : Type*} [Fintype A] [Fintype Z]
    {D : Process (BitString n) A Z}
variable {b : Budget} {h : BooleanFunction n} {μ : BitString n → ℝ}

/-- Complex signed weighting with arbitrary real masses. -/
def signed (h : BooleanFunction n) (μ : BitString n → ℝ) (x : BitString n) : ℂ :=
  if h x then (μ x : ℂ) else -(μ x : ℂ)

def advantage (D : Process (BitString n) A Z) (T : ℕ) (h : BooleanFunction n)
    (x : BitString n) : ℝ :=
  if h x then D.accept T x - 1/2 else 1/2 - D.accept T x

/-- If no observation using the degree budget has any correlation with
the answer, the final test has exactly zero weighted advantage. The
weights may be supported on any subset at all. -/
theorem Covers.zero (hb : Covers D θ b T) (hc : Cancels θ (b.total T) (signed h μ)) :
    ∑ x, μ x * advantage D T h x = 0 := by
  have hz := (hb.quadratic.minus (Degree.constant (1/2))) _ hc
  have he := congrArg Complex.re hz
  rw [Complex.re_sum,Complex.zero_re] at he
  refine Eq.trans (sum_congr rfl fun x _ => ?_) he
  cases hh : h x <;> simp [signed,hh,advantage,Process.accept,prob]
  ring

theorem Covers.correlation (hb : Covers D θ b T)
    (ha : ∑ x, μ x * advantage D T h x ≠ 0) :
    ∃ g, Local θ (b.total T) g ∧ ∑ x, signed h μ x * g x ≠ 0 := by
  by_contra! hz
  exact ha (hb.zero hz)

/-- Any success strictly above one half on the support of μ suffices. -/
theorem Covers.positive (hb : Covers D θ b T) (hm : ∀ x, 0 ≤ μ x)
    (hp : ∃ x, 0 < μ x) (hg : ∀ x, 0 < μ x → 0 < advantage D T h x) :
    ¬ Cancels θ (b.total T) (signed h μ) := by
  intro hc
  obtain ⟨x,hx⟩ := hp
  have hh : 0 < ∑ x, μ x * advantage D T h x := by
    refine sum_pos' ?_ ⟨x,mem_univ _,mul_pos hx (hg x hx)⟩
    intro y _
    rcases (hm y).eq_or_lt with hy|hy
    · rw [← hy,zero_mul]
    exact (mul_pos hy (hg y hy)).le
  exact hh.ne' (hb.zero hc)

theorem Covers.decides (hb : Covers D θ b T) (hg : D.Decides T h) :
    ¬ Cancels θ (b.total T) (signed h (fun _ => 1)) := by
  refine hb.positive (fun _ => zero_le_one) ⟨fun _ => false,zero_lt_one⟩ (fun x _ => ?_)
  have hx := hg x
  cases hh : h x <;> simp only [advantage,hh,Bool.false_eq_true,ite_true,ite_false] at hx ⊢ <;>
    linarith only [hx]

end QGCT.Quantum.SatCorrelation
