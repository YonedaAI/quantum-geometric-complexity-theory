module

public import QGCT.Masking.QueryBias
public import QGCT.Masking.QueryMoment
public import QGCT.Masking.NoiseEntries
public import QGCT.Masking.NoiseRadius
public import QGCT.Masking.NoiseReadout

/-!
# Noise in coherent query experiments on a randomly translated table

The gap is an absolute difference of averaged probabilities. The same
uniformly random translation is used throughout one experiment. A
sparse table of m ones gives discrepancy at most 4 t² m / 2ⁿ against
the zero table, regardless of workspace and interleaving unitaries.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Noise

namespace Coherent

variable {n t : ℕ} {ε δ : ℝ} {f g : BooleanFunction n}

def Close (f g : BooleanFunction n) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ (Z : Type) [Fintype Z], ∀ (x : Space n Z), ‖x‖ = 1 → ∀ (U : Gates n Z),
    ∀ (A : Module.End ℂ (Space n Z)), A.IsSymmetric → IsEffect A →
      |total f x U A t - total g x U A t| ≤ ε * 2^n

theorem Close.mono (h : Close f g t ε) (hle : ε ≤ δ) : Close f g t δ :=
  fun Z _ x hx U A hs hA => (h Z x hx U A hs hA).trans
    (mul_le_mul_of_nonneg_right hle (by positivity))

theorem Same.close (h : Same f g t) (he : 0 ≤ ε) : Close f g t ε := by
  intro Z _ x hx U A hs hA
  rw [h Z x hx U A hs hA,sub_self,abs_zero]
  positivity

theorem Close.entries (h : Close f g t ε) : EntryClose f g (2*t) (2*ε) := by
  intro d hd xs
  obtain ⟨s,hs⟩ := readout hd xs
  have hh := h Bool (initial s) (packet_unit _ _) (gates s) _ (project_symm (s t)) (project_bound _)
  rw [div_le_iff₀ (by positivity),← add_sub_add_left_eq_sub _ _ ((2:ℝ)^n),← hs,← hs,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

theorem same_of_entries (h : EntryClose f g (2*t) 0) : Same f g t := by
  apply same_of_agreement
  intro d hd xs
  have he := (div_le_iff₀ (by positivity : (0:ℝ)<2^n)).mp (h d hd xs)
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at he
  exact he

theorem xor_involutive (Z : Type*) [Fintype Z] (f : BooleanFunction n) :
    Function.Involutive (bitOracle Z f) := by
  intro v
  apply PiLp.ext
  rintro ⟨⟨a,z⟩,b⟩
  simp

theorem empty_oracle (Z : Type*) [Fintype Z] (n : ℕ) :
    bitOracle Z (emptyTable n) = ident _ := by
  apply LinearIsometryEquiv.ext
  intro v
  apply PiLp.ext
  rintro ⟨⟨a,z⟩,b⟩
  simp [emptyTable,ident]

theorem empty_total (Z : Type*) [Fintype Z] (x : Space n Z) (U : Gates n Z)
    (A : Module.End ℂ (Space n Z)) (t : ℕ) :
    total (emptyTable n) x U A t = 2^n * prob A (queryRun x U (ident _) t) := by
  simp [total,show translates (emptyTable n) = fun _ => emptyTable n from rfl,empty_oracle,BitString]

theorem incidence (f : BooleanFunction n) (a : BitString n) :
    addressIncidence (fun _ => 1) (emptyTable n) (translates f) a = edits f (emptyTable n) := by
  unfold addressIncidence edits
  rw [← sum_boole]
  apply Fintype.sum_equiv (Rigidity.translate a)
  intro i
  simp only [Rigidity.translate_apply,translates,shift_comm i a,emptyTable,ne_comm]

theorem sparse_bound (f : BooleanFunction n) {Z : Type*} [Fintype Z]
    (x : Space n Z) (hx : ‖x‖ = 1) (U : Gates n Z)
    (A : Module.End ℂ (Space n Z)) (hs : A.IsSymmetric) (hA : IsEffect A) (t : ℕ) :
    |total f x U A t - total (emptyTable n) x U A t| ≤
      4 * (t:ℝ)^2 * edits f (emptyTable n) := by
  have hb := bitOracle_budget Z (emptyTable n) (translates f) (fun _ => 1)
    (fun _ => zero_le_one) (edits f (emptyTable n)) (fun a => (incidence f a).le)
  rw [empty_oracle] at hb
  have hh := bias (fun i => xor_involutive Z (translates f i)) hb (by positivity) x hx U t hs hA
  rw [abs_sub_comm,empty_total,total]
  simpa [sum_sub_distrib,BitString] using hh

theorem sparse_close (he : 0 ≤ ε) (hd : edits f (emptyTable n) ≤ radius n (t^2) ε) :
    Close f (emptyTable n) t ε := by
  intro Z _ x hx U A hs hA
  apply (sparse_bound f x hx U A hs hA t).trans
  have hh := radius_lower (n := n) (k := t^2) he
  rw [Nat.cast_pow] at hh
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) (by positivity)).trans hh

end Coherent

end QGCT.Masking
