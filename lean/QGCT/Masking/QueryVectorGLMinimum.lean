module

public import QGCT.Masking.QueryVectorGLShift

/-!
# The unrestricted avoiding optimum survives all unsigned slot symmetries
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
namespace Fiber


open FiniteField QGCT.GeometricComplexity QGCT.Langlands QGCT.Langlands.Arithmetic Matrix

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)


variable {F G : BitString n → BitString j} {c : ℕ}

def ParallelToUnsigned (B : GL V ℂ) :=
  ∀ d : CosetSection H, Commute B (probeFrob h d (fun _ => false : BooleanFunction n))

def avoidingRanks (F G : BitString n → BitString j) (U : GL V ℂ)
    (P : GL V ℂ → Prop) : Set ℕ :=
  {z | ∃ B : GL V ℂ, Avoids (labels F) (labels G) B.val ∧
    ParallelToUnsigned h B ∧ P B ∧ (U.val-B.val).rank = z}

theorem uniform_lower {U : GL V ℂ} (hu : UniformTransport h F G U)
    (hf : UniformLabels F c) {B : Matrix V V ℂ}
    (hv : Avoids (labels F) (labels G) B) :
    c^H.index ≤ (U.val-B).rank := by
  have ht := (label_support h hu).avoids_lower hv (fun _ => origin j)
  have hh : UniformLabels (labels (I:=Q) F) (c^Fintype.card Q) := hf.tensor
  rw [hh _,Fintype.card_eq_nat_card (α:=Q),← Subgroup.index_eq_card] at ht
  exact ht

theorem uniform_minimum {U : GL V ℂ} (hu : UniformTransport h F G U)
    (hf : UniformLabels F c) (hj : 0<j) :
    IsLeast (avoidingRanks h F G U (fun _ => True)) (c^H.index) := by
  have how (B : GL V ℂ) (hv : Avoids (labels F) (labels G) B.val) :=
    uniform_lower h hu hf hv
  refine ⟨?_,?_⟩
  · have : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
    obtain ⟨e,he⟩ := hf.chart
    let g := Prod.snd ∘ e
    have hg : Partitioned (labels (I:=Q) F) (fun z => g ∘ z) :=
      chart_tensor e he
    obtain ⟨B,hB⟩ := pooled_unit (K:=ℂ) hg
    have hv : Avoids (labels F) (labels G) (U*B).val := by
      apply (label_support h hu).multiply_avoids
      rw [hB]
      exact pooled_off hg
    have hs : ParallelToUnsigned h (U*B) := fun d =>
      (show Commute U (probeFrob h d (fun _ => false : BooleanFunction n)) from
        hu d (fun _ => false) _).mul_left (pooled_shift h d g B hB)
    refine ⟨_,hv,hs,trivial,le_antisymm ?_ (how _ hv)⟩
    rw [Units.val_mul,hB,mul_sub,mul_one,sub_sub_cancel]
    apply (Matrix.rank_mul_le_right ..).trans
    apply (rank_pooled ..).trans
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_eq_nat_card (α:=Q),← Subgroup.index_eq_card]
  rintro _ ⟨_,hv,_,_,rfl⟩
  exact how _ hv


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
