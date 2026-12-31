module

public import QGCT.Masking.QueryVectorGLPoolCap
public import Mathlib.Algebra.Order.Floor.Div

/-!
# The top spectral interval and all integral caps without a symmetry constraint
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

open Matrix QGCT.GeometricComplexity
namespace Fiber

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Field K]
    {F G : I → J} {U : GL I K} {V : Matrix I I K}

variable [DecidableEq J] {A : GL I ℂ} {a : J} {q : ℝ}

def spectralRanks (F G : I → J) (A : GL I ℂ) (q : ℝ) : Set ℕ :=
  {z | ∃ B : GL I ℂ, Avoids F G B.val ∧ EigenCap (A.inv*B.val) q ∧ (A.val-B.val).rank=z}

theorem LabelSupport.spectral_interval (ha : LabelSupport F G A.val)
    (hmax : Largest F a) (hs : 2*#(labelClass F a)≤Fintype.card I)
    (hk : 2≤k) (he : 3≤k ∨ Even (Fintype.card I)) (hq : (k:ℝ)-1≤q)
    (hl : ∀ B : GL I ℂ, Avoids F G B.val → EigenCap (A.inv*B.val) q →
      Fintype.card I≤k*(A.val-B.val).rank) :
    IsLeast (spectralRanks F G A q)
      (max #(labelClass F a) (Fintype.card I ⌈/⌉ k)) := by
  let L := #(labelClass F a)
  let D := Fintype.card I
  have hn : D ≠ 1 := by
    intro he
    have : Nonempty I := Fintype.card_pos_iff.mp (by change 0<D;omega)
    let i := Classical.choice this
    have hi : 0 < #(labelClass F (F i)) := card_pos.mpr ⟨i,by simp [labelClass]⟩
    have h := hmax (F i)
    unfold D at he
    omega
  let r := max L (D ⌈/⌉ k)
  have lower (B : GL I ℂ) (hb : Avoids F G B.val) (hc : EigenCap (A.inv*B.val) q) :
      r ≤ (A.val-B.val).rank :=
    max_le (ha.avoids_lower hb a) ((ceilDiv_le_iff_le_mul (by omega : 0<k)).mpr (hl B hb hc))
  refine ⟨?_,?_⟩
  · have hd : D ≤ k*(D/2) := by
      rcases he with he|he
      · exact le_trans (by omega : D≤3*(D/2)) (Nat.mul_le_mul_right _ he)
      obtain ⟨v,hv⟩ := he
      change D=_ at hv
      exact le_trans (by omega : D≤2*(D/2)) (Nat.mul_le_mul_right _ hk)
    have hr : 2*r≤D := by
      have h1 := (ceilDiv_le_iff_le_mul (by omega : 0<k)).mpr hd
      change 2*L≤D at hs
      unfold r
      omega
    have ht : D ≤ k*r :=
      (ceilDiv_le_iff_le_mul (by omega : 0<k)).mp (le_max_right _ _)
    obtain ⟨B,hb,hc,hh⟩ := ha.spectral_witness (r:=r)
      (fun b => (hmax b).trans (le_max_left _ _)) hr hk ht
    exact ⟨B,hb,hc.relax hq,le_antisymm hh (lower B hb (hc.relax hq))⟩
  rintro _ ⟨B,hb,hc,rfl⟩
  exact lower B hb hc

theorem LabelSupport.integral_minimum (ha : LabelSupport F G A.val)
    (hmax : Largest F a) (hs : 2*#(labelClass F a)≤Fintype.card I)
    (hk : 2≤k) (he : 3≤k ∨ Even (Fintype.card I)) :
    IsLeast (spectralRanks F G A ((k:ℝ)-1))
      (max #(labelClass F a) (Fintype.card I ⌈/⌉ k)) := by
  apply ha.spectral_interval hmax hs hk he le_rfl
  intro B hb hc
  have hp : 0≤(k:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤k))
  have hh := ha.spectral hb hc hp
  rw [add_sub_cancel,mul_comm] at hh
  exact_mod_cast hh

theorem LabelSupport.endpoint_minimum [Fintype J] (ha : LabelSupport F G A.val)
    (hmax : Largest F a) (hs : 2*#(labelClass F a)≤Fintype.card I)
    (hj : 4≤Fintype.card J) (hq : (Fintype.card J:ℝ)-2≤q)
    (hq' : q < (Fintype.card J:ℝ)-1) :
    IsLeast (spectralRanks F G A q)
      (max #(labelClass F a) (Fintype.card I ⌈/⌉ (Fintype.card J-1))) := by
  apply ha.spectral_interval hmax hs (by omega) (Or.inl (by omega))
  · rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith
  exact fun _ hb hc => ha.jump hb hc (by omega) hq'


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
