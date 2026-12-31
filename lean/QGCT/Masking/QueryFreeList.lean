module

public import QGCT.Masking.QueryFreeEffect

/-!
# Coherent probes of a weighted list of addresses

A uniform superposition over k independent list entries gives an
inner product equal to the k-th power of the empirical correlation.
Changing one row by a known Boolean table moves its sign into the
other factor of this correlation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum QGCT.Moments Noise
open scoped Classical

namespace Coherent.Free

open Fingerprint
open QGCT.Masking.Coherent.Dense (mask mask_size mask_char)
open Cycles (row row_sign)

variable {n m c k t : ℕ} (z : Fin m → BitString n)

def probes (z : Fin m → BitString n) (k : ℕ) (f : BooleanFunction n) :=
  state (fun w : Fin k → Fin m => mask (z ∘ w)) f

theorem prepared [NeZero m] (hk : k ≤ t) :
    Reaches (bitOracle (Bool × (Fin k → Fin m))) t (probes z k) :=
  reaches _ (fun w => (mask_size (z ∘ w)).trans hk)

theorem inner_probes [NeZero m] (k : ℕ) (f g : BooleanFunction n) :
    inner ℂ (probes z k f) (probes z k g) =
      (((correlation f z g (origin n) / (m:ℝ)) ^ k:ℝ):ℂ) := by
  have hm := Nat.pos_of_ne_zero (NeZero.ne m)
  let J := Fin k → Fin m
  have he : ∑ w : J, ∏ i, sign (f (z (w i))) * sign (g (z (w i))) =
      correlation f z g (origin n) ^ k := by
    simpa only [prod_const,card_univ,Fintype.card_fin,correlation,shift_origin] using
      (Fintype.prod_sum (fun (_ : Fin k) (i : Fin m) => sign (f (z i))*sign (g (z i)))).symm
  have hh : normal J ^ 2 * correlation f z g (origin n) ^ k =
      (correlation f z g (origin n) / (m:ℝ)) ^ k := by
    have hc : (Fintype.card J:ℝ) = (m:ℝ)^k := by simp [J]
    rw [div_pow,eq_div_iff (by positivity),mul_right_comm,← hc,mul_comm _ (Fintype.card J:ℝ),
      normal_sq,one_mul]
  rw [← hh,← he,Complex.ofReal_mul,Complex.ofReal_sum,mul_sum,probes,probes,state,state,pack_inner]
  apply sum_congr rfl
  intro w _
  simp only [inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,rest_norm,
    Complex.conj_ofReal,mask_char,prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_pow,
    Function.comp_apply]
  push_cast
  ring

theorem sign_combine (u v : BooleanFunction n) (x) :
    sign (combine u v x) = sign (u x) * sign (v x) := by
  unfold combine
  cases u x <;> cases v x <;> norm_num [sign]

theorem row_add (g : BooleanFunction n) (a b : Fin c → BitString n) :
    row g (c+c) (Fin.append a b) = combine (row g c a) (row g c b) := by
  funext x
  apply show Function.Injective sign from by intro u v;cases u <;> cases v <;> norm_num [sign]
  rw [row_sign,Fin.prod_univ_add,sign_combine,row_sign,row_sign]
  simp only [Fin.append_left,Fin.append_right]

theorem cross [NeZero m] (k : ℕ) (u g : BooleanFunction n) (a b : Fin c → BitString n) :
    ‖inner ℂ (probes z k (row g c a)) (probes z k (combine u (row g c b)))‖^2 =
      correlation u z (row g (c+c) (Fin.append a b)) (origin n) ^ (2*k) / (m:ℝ)^(2*k) := by
  have he : correlation (row g c a) z (combine u (row g c b)) (origin n) =
      correlation u z (row g (c+c) (Fin.append a b)) (origin n) := by
    simp only [correlation,shift_origin,row_add,sign_combine]
    exact sum_congr rfl fun _ _ => by ring
  rw [inner_probes,he,Complex.norm_real,Real.norm_eq_abs,sq_abs,← pow_mul,mul_comm k,div_pow]

end Coherent.Free

end QGCT.Masking
