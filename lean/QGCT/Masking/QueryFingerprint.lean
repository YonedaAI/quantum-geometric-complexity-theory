module

public import QGCT.Masking.QueryFingerprintPlan

/-!
# A uniform superposition of arbitrary marked characters

All branches share one oracle and one budget. Their addresses and
activity flags can differ at every step. The number of calls is the
largest number of marked positions in a branch.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum Real

namespace Coherent.Fingerprint

variable {n t : ℕ} {J : Type} [Fintype J]

def normal (J : Type) [Fintype J] := (√(Fintype.card J:ℝ))⁻¹

theorem normal_sq (J : Type) [Fintype J] [Nonempty J] :
    Fintype.card J * normal J ^ 2 = (1:ℝ) := by
  rw [normal,inv_pow,sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]

def state (S : J → Finset (BitString n)) (f : BooleanFunction n) : Space n (Bool × J) :=
  pack fun j => (normal J:ℂ) • character f (S j) • rest n

theorem batch (s : J → Plan n) (f : BooleanFunction n) (t : ℕ) :
    queryRun (pack fun j => (normal J:ℂ) • initial (s j))
      (fun k => parallel fun j => gates (s j) k) (bitOracle (Bool × J) f) t =
      pack fun j => (normal J:ℂ) • queryRun (initial (s j)) (gates (s j))
        (bitOracle Bool f) t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [queryRun,ih,bit_pack,parallel_pack]
    exact congrArg pack (funext fun j => by simp only [queryRun,map_smul])

theorem reaches [Nonempty J] (S : J → Finset (BitString n)) (ht : ∀ j, #(S j) ≤ t) :
    Reaches (bitOracle (Bool × J)) t (state S) := by
  choose s hs using fun j => phase_plan (S j) (ht j)
  refine ⟨pack fun j => (normal J:ℂ) • initial (s j),?_,
    fun k => parallel fun j => gates (s j) k,fun f => ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp only [pack_norm,norm_smul,initial,packet_unit,mul_one,Complex.norm_real,
      Real.norm_eq_abs,sq_abs,sum_const,card_univ,nsmul_eq_mul,normal_sq,one_pow]
  rw [batch]
  simp only [hs,state]

end Coherent.Fingerprint

end QGCT.Masking
