module

public import QGCT.Langlands.ArithmeticGenerators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Odd sign support in every coset section

Relative to the unsigned Frobenius, the tensor of signs has odd
weight. This follows by evaluating the constant negative character on
a constant row. Its trace recovers the original acceptance count even
if the number of tensor slots is even.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open FiniteField PowerSeries Finset QGCT.GeometricComplexity

namespace QGCT.Langlands.Arithmetic

open Matrix

variable {I W : Type*} [Fintype W] [DecidableEq W]

theorem trace_tensorGL [Fintype I] [DecidableEq I] (A : I → GL W ℂ) :
    (tensorGL A).val.trace = ∏ i, (A i).val.trace := by
  simp only [tensorGL_val, trace, diag_apply, twistedTensor_apply, Equiv.Perm.one_apply]
  rw [Fintype.prod_sum]

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension k p m / k))}
    (h : 2 ∣ Nat.card H)

/-- The value of the nontrivial quadratic character, encoded as a bit. -/
def active (a : H) : Bool := decide ((probeParameter h (fun _ : Unit => true) a).val () () = -1)

theorem probeParameter_active (f : W → Bool) (a : H) :
    probeParameter h f a = if active h a then phaseUnit f else 1 := by
  classical
  obtain ⟨n,_,rfl⟩ := mem_image.mp
    (mem_zpowers_iff_mem_range_orderOf.mp (returnFrob_generates k p m a))
  rcases Nat.even_or_odd' n with ⟨j,rfl|rfl⟩ <;>
    norm_num [active, map_pow, pow_succ, pow_mul, phaseUnit_sq, Phase.matrix] <;>
    rw [← pow_two,phaseUnit_sq,one_pow]

variable [Fintype (Gal(Extension k p m / k) ⧸ H)] [DecidableEq (Gal(Extension k p m / k) ⧸ H)]
    (s : CosetSection H)

local notation "Q" => Gal(Extension k p m / k) ⧸ H

/-- Number of active slots for this Frobenius and this section. -/
def activeWeight : ℕ := #{i : Q | active h (s.transition (frob k p m) i)}

omit [DecidableEq W] [Fintype W] in
theorem activeWeight_odd : Odd (activeWeight h s) := by
  have he := induced_constant_diagonal h s (fun _ : Unit => true) ()
  rw [CosetSection.induce_entry] at he
  have hx (a : H) : (probeParameter h (fun _ : Unit => true) a).val () () =
      if active h a then -1 else 1 := by
    rw [probeParameter_active]
    split <;> simp [Phase.matrix]
  simp only [hx, ← prod_filter, prod_const] at he
  change (-1 : ℂ) ^ activeWeight h s = -1 at he
  by_contra hh
  rw [(Nat.not_odd_iff_even.mp hh).neg_one_pow] at he
  norm_num at he

/-- Remove the unsigned slot permutation from the signed Frobenius. -/
def relativeFrob (f : W → Bool) : GL (Q → W) ℂ :=
  probeFrob h s f * (probeFrob h s (fun _ : W => false))⁻¹

theorem relativeFrob_tensor (f : W → Bool) :
    relativeFrob h s f =
      tensorGL (fun i => probeParameter h f (s.transition (frob k p m) i)) := by
  have hh := induce_probe_xor h s f (fun _ => false) (frob k p m)
  simp only [Bool.xor_false] at hh
  rw [relativeFrob, probeFrob, probeFrob, hh, mul_inv_cancel_right]

theorem relativeFrob_trace (f : W → Bool) :
    (relativeFrob h s f).val.trace =
      (Phase.matrix f).trace ^ activeWeight h s *
      (Fintype.card W : ℂ) ^ (Fintype.card Q - activeWeight h s) := by
  have ht (a : H) : (probeParameter h f a).val.trace =
      if active h a then (Phase.matrix f).trace else (Fintype.card W : ℂ) := by
    rw [probeParameter_active]
    split <;> simp [trace_one]
  rw [relativeFrob_tensor, trace_tensorGL]
  simp only [ht, prod_ite, prod_const]
  have hc := card_filter_add_card_filter_not (s := (univ : Finset Q))
    (fun i => active h (s.transition (frob k p m) i) = true)
  rw [card_univ] at hc
  unfold activeWeight
  rw [← hc, Nat.add_sub_cancel_left]

theorem relativeFrob_trace_iff_count (f g : W → Bool) :
    (relativeFrob h s f).val.trace = (relativeFrob h s g).val.trace ↔
      Phase.count f = Phase.count g := by
  rw [relativeFrob_trace, relativeFrob_trace, Phase.trace_eq, Phase.trace_eq]
  constructor
  · intro he
    cases isEmpty_or_nonempty W with
    | inl he => simp [Phase.count, Quantum.accepting]
    | inr hw =>
      have hh := mul_right_cancel₀
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card W : ℂ) ≠ 0)) he
      have hr : ((Fintype.card W : ℝ) - 2 * Phase.count f) ^ activeWeight h s =
          ((Fintype.card W : ℝ) - 2 * Phase.count g) ^ activeWeight h s := by
        apply Complex.ofReal_injective
        push_cast
        exact hh
      have hc := (activeWeight_odd h s).pow_injective hr
      exact Nat.cast_injective (R := ℝ)
        (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (sub_right_inj.mp hc))
  · intro hh
    rw [hh]

end QGCT.Langlands.Arithmetic
