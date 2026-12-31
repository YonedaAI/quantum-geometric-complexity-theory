module

public import QGCT.Masking.QueryVectorTraceSet

/-!
# Balanced and imbalanced simultaneous spaces with a finite dimension estimate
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

variable {D : ℕ → ℕ}

variable {r : ℕ} {φ : BitString j → BitString n}
    {L : Set (BooleanFunction j)} {π : BooleanFunction j} {U : Payload j}
    {T : BitString d → Payload j} {J : Encoder n j}

theorem DecoderBudget.space {z : ℕ} (h : DecoderBudget j p w)
    (hφ : Function.Injective φ) (hr : r≤2^j) (hl : 2^j≤2^z*r)
    (hc : d + classExponent j m + traceLoss n k r z ≤ w) :
    ∃ T : BitString d → Payload j, SpaceOf φ (decoders j p m) k r T := by
  let S := decoders j p m
  have hh : 2^d * #(failures φ S k r) ≤ (2^j)^(2^j) := by
    apply (Nat.mul_le_mul_left _ (failure_trace φ S (p:=p) (fun _ hπ => hπ.1) k r)).trans
    apply le_trans _ (show 2^w * p^(2^j) ≤ (2^j)^(2^j) from h)
    rw [← mul_assoc,← mul_assoc]
    apply Nat.mul_le_mul_right
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0<2) hc)
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (decoder_count ..)) (trace_count hφ hr hl _)
  obtain ⟨T,hT,ht⟩ := avoid (failures φ S k r) hh
  refine ⟨T,hT,fun x hx π hπ g hg => ?_⟩
  by_contra hn
  apply ht x hx
  exact mem_biUnion.mpr ⟨(π,g),mem_product.mpr ⟨Set.mem_toFinset.mpr hπ,
    Set.mem_toFinset.mpr hn⟩,mem_filter.mpr ⟨mem_univ _,hg.symm⟩⟩

/-- All dimensions admitting protection against every balanced decoder
of maximum submodular price at most k. -/
def Feasible (φ : BitString j → BitString n) (k r d : ℕ) :=
  ∃ T : BitString d → Payload j, SpaceOf φ (decoders j (2^(j-1)) k) k r T

theorem lower_dimension (hφ : Function.Injective φ) (hj : 0<j)
    (hm : classExponent j k + (n+1+classExponent n k) ≤ 2^l)
    (he : l≤j) (hd : d+(j-l+3)*2^l ≤ 2^j) : Feasible φ k (2^l) d := by
  have hp : 2^j ≤ 2^(j-l)*2^l := by rw [← pow_add,Nat.sub_add_cancel he]
  apply (DecoderBudget.balanced hj).space hφ (Nat.pow_le_pow_right (by decide) he) hp
  rw [traceLoss]
  rw [show (j-l+3)*2^l=(j-l+2)*2^l+2^l by ring] at hd
  omega

theorem Feasible.upper (h : Feasible φ k (2^(l+1)) d)
    (hφ : Function.Injective φ) (hj : 0<j) (hk : 6*(j+1)≤k)
    (he : l≤j) : d+(j-l)*2^l ≤ 2^j := by
  obtain ⟨T,hT⟩ := h
  have hp := Component.coord (j:=j) ⟨0,hj⟩
  exact hT.redundancy hφ (hp.mem hj le_rfl hk) hp (by omega)
    (by rw [pow_succ']) (by rw [← pow_add,Nat.sub_add_cancel he])

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
