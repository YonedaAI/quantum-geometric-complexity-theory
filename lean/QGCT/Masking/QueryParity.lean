module

public import QGCT.Masking.QueryPacket
public import QGCT.Quantum.Optimal

/-!
# Reading two translated phase labels per coherent XOR call

An exact two-branch experiment with a single workspace bit. The final
rank-one projection reads the parity of all active requests. Every
setting has a direct realization as a binary POVM.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {n : ℕ}

abbrev Plan (n : ℕ) := ℕ → Slot n

def gates (s : Plan n) : Gates n Bool := fun i => (carrier (s i)).trans (carrier (s (i+1)))

def initial (s : Plan n) := packet (s 0) (fun _ => false)

def parity (s : Plan n) (f : BooleanFunction n) : ℕ → Bool → Bool
  | 0, _ => false
  | j+1, b => parity s f j b ^^ value (s j) f b

theorem run (s : Plan n) (f : BooleanFunction n) (t : ℕ) :
    queryRun (initial s) (gates s) (bitOracle Bool f) t =
      packet (s t) (parity s f t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [queryRun,ih,packet_oracle,gates,LinearIsometryEquiv.trans_apply,carrier_packet]
    rfl

def project (s : Slot n) := scaledRankOne (packet s (fun _ => false)) 1

theorem project_symm (s : Slot n) : (project s).IsSymmetric := scaledRankOne_symmetric _ _

theorem project_bound (s : Slot n) : IsEffect (project s) :=
  scaledRankOne_isEffect _ _ zero_lt_one (by rw [packet_unit,one_pow])

theorem inner_home (n : ℕ) (c : Bool → Bool) :
    inner ℂ (home n (fun _ => false)) (home n c) = (tone (c false) + tone (c true))/2 := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type_right]
  simp [Fintype.sum_prod_type_right,home,RCLike.inner_apply,tone,apply_ite,sign]
  have hh : starRingEnd ℂ 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  rw [hh]
  cases c true <;> cases c false <;> norm_num

theorem project_prob (s : Slot n) (c : Bool → Bool) :
    2 * prob (project s) (packet s c) = 1 + sign (c false) * sign (c true) := by
  rw [project,prob_scaledRankOne,packet,packet,LinearIsometryEquiv.inner_map_map,inner_home]
  cases c false <;> cases c true <;> norm_num [tone,sign]

def phase (s : Slot n) (f : BooleanFunction n) :=
  sign (value s f false) * sign (value s f true)

theorem phase_product (s : Plan n) (f : BooleanFunction n) (t : ℕ) :
    sign (parity s f t false) * sign (parity s f t true) = ∏ j ∈ range t, phase (s j) f := by
  have hx (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
    cases a <;> cases b <;> simp [sign]
  induction t with
  | zero => simp [parity,sign]
  | succ t ih =>
    rw [parity,parity,hx,hx,prod_range_succ,← ih,phase]
    ring

theorem run_prob (s : Plan n) (f : BooleanFunction n) (t : ℕ) :
    2 * prob (project (s t)) (queryRun (initial s) (gates s) (bitOracle Bool f) t) =
      1 + ∏ j ∈ range t, phase (s j) f := by
  rw [run,project_prob,phase_product]

theorem run_povm (s : Plan n) (f : BooleanFunction n) (t : ℕ) :
    2 * (binaryPOVM _ (project_symm (s t)) (project_bound (s t))).prob
        (queryRun (initial s) (gates s) (bitOracle Bool f) t) true =
      1 + ∏ j ∈ range t, phase (s j) f := by
  rw [binaryPOVM_prob,run_prob]

end Coherent

end QGCT.Masking
