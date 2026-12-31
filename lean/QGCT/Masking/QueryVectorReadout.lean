module

public import QGCT.Masking.QueryVectorPlaceLaw
public import QGCT.TensorPricing.GraphTransfer

/-!
# The coefficient gap as a Born probability gap and as a function of least network costs
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix
open scoped PowerSeries.WithPiTopology

variable {I : Type*} {c : ℕ} {F G : BitString n → BitString j}
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)

    (P : Place K)

open PowerSeries
variable {A W D : ℕ → ℕ} {u a : ℝ}

open QGCT.TensorPricing
variable {X : Type*} [PseudoMetricSpace X] (x y : X)

def level {Z : Type*} [Fintype Z] [DecidableEq Z] (f : Z → Bool) : ℝ :=
  (2:ℝ)^(sInf (networkPrices x y (Phase.pointed f))/dist x y)

theorem level_eq (hxy : 0<dist x y) {Z : Type*} [Fintype Z] [DecidableEq Z] (f : Z → Bool) :
    level x y f = Phase.count f + (1:ℝ) := by
  have ht := (Phase.optimal_pointed_network x y f).csInf_eq
  have hp : 0<Real.log 2 := Real.log_pos (by norm_num)
  rw [level,ht,mul_div_cancel_left₀ _ hxy.ne',bits,Real.rpow_def_of_pos (by norm_num),
    mul_div_cancel₀ _ hp.ne',Real.exp_log (by positivity),Nat.cast_add,Nat.cast_one]

def networkGap (R : Reader I n j c) (test : (I → Bool) → Bool)
    (F G : BitString n → BitString j) :=
  2*|level x y (test ∘ R.row F) - level x y (test ∘ R.row G)| / ((2:ℝ)^n)^c

def bornGap (R : Reader I n j c) (test : (I → Bool) → Bool)
    (F G : BitString n → BitString j) :=
  2*|Phase.born (test ∘ R.row F) - Phase.born (test ∘ R.row G)|

theorem network_born (hxy : 0<dist x y) (R : Reader I n j c) (test : (I → Bool) → Bool)
    (F G : BitString n → BitString j) : networkGap x y R test F G = bornGap R test F G := by
  rw [networkGap,bornGap,level_eq x y hxy,level_eq x y hxy,add_sub_add_right_eq_sub,
    Phase.born_eq,Phase.born_eq,← sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Fin c → BitString n)))]
  simp [BitString,mul_div_assoc]

theorem Reader.count (R : Reader I n j c) (test : (I → Bool) → Bool)
    (F : BitString n → BitString j) : R.observed F (sign ∘ test) =
      ((2:ℝ)^n)^c - 2*Phase.count (test ∘ R.row F) := by
  apply Complex.ofReal_injective
  rw [← R.trace,Phase.trace_eq]
  simp [BitString]

theorem distance_network (ho : Magnitude.active H P) (hi : Nat.gcd H.index (degree P)=1)
    (hxy : 0<dist x y) (R : Reader I n j c) (test : (I → Bool) → Bool)
    (F G : BitString n → BitString j) :
    distance h s t P R test F G = networkGap x y R test F G := by
  rw [distance_eq h s t P ho hi,R.count,R.count,networkGap,level_eq x y hxy,level_eq x y hxy,
    add_sub_add_right_eq_sub,sub_sub_sub_cancel_left,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_sub_comm]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
