module

public import QGCT.Masking.QueryVectorGLFlip

/-!
# Sharp gap between copying and unrestricted alignment under the same slot symmetries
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

theorem uniform_copy_minimum {U : GL V ℂ} (hu : UniformTransport h F G U)
    (hc : PreservesCopy U.val) (hf : UniformLabels F c) (hj : 0<j) :
    IsLeast (avoidingRanks h F G U (fun B => PreservesCopy B.val)) ((2^n)^H.index/2) := by
  have hr : Fintype.card V = (2^n)^H.index := by
    rw [Fintype.card_fun,rows,Fintype.card_eq_nat_card (α:=Q),Subgroup.index_eq_card]
  obtain ⟨e,hi,he⟩ := hf.flip hj
  let ρ := lifted (I:=Q) e
  have hh (x : V) : labels F x ≠ labels F (ρ x) := by
    intro he'
    exact he (x 1) (congrFun he' (1:Q))
  obtain ⟨hv,hz⟩ := (label_support h hu).copy_flip ρ (lifted_involutive hi) hh
  have hp : PreservesCopy (U*basisPerm ℂ ρ).val := copied_product hc
    (by rw [basisPerm_val];exact preservesCopy_basisMap _)
  have hl := (label_support h hu).copy_lower hv hp
  rw [← hr]
  refine ⟨⟨_,hv,?_,hp,by omega⟩,?_⟩
  · have ht := lifted_uniform h (f:=fun _ => false) (g:=fun _ => false) e (fun _ => rfl)
    intro d
    apply (show Commute U (probeFrob h d (fun _ => false : BooleanFunction n)) from
      hu d (fun _ => false) _).mul_left
    exact ht d (fun _ => false) _
  rintro _ ⟨B,hB,_,hb,rfl⟩
  have := (label_support h hu).copy_lower hB hb
  omega

theorem uniform_gap {U : GL V ℂ} (hu : UniformTransport h F G U)
    (hc : PreservesCopy U.val) (hf : UniformLabels F (2^(n-j))) (hj : 0<j) (hn : j≤n) :
    IsLeast (avoidingRanks h F G U (fun _ => True)) (2^((n-j)*H.index)) ∧
    IsLeast (avoidingRanks h F G U (fun B => PreservesCopy B.val)) (2^(n*H.index-1)) := by
  constructor
  · rw [pow_mul]
    exact uniform_minimum h hu hf hj
  have he : (2^n)^H.index/2 = (2:ℕ)^(n*H.index-1) := by
    have hh : 0<H.index := H.index_pos
    have hp : 0<n*H.index := Nat.mul_pos (by omega) hh
    rw [← pow_mul,← Nat.sub_add_cancel hp,pow_succ,Nat.mul_div_cancel _ (by decide)]
    simp
  rw [← he]
  exact uniform_copy_minimum h hu hc hf hj


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
