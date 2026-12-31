module

public import QGCT.Masking.QueryLocalProfile

/-!
# Even return collapses every nonempty family to rank one

The graph price vanishes, and a single arbitrary prototype with
weight equal to the class cardinality reproduces every raw trace.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open FiniteField QGCT.TensorPricing QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.PlaceGram

open Witness Leading

variable {n q : ℕ} {F : Finset (BooleanFunction n)} {D : Data n q}

structure Collapse (D : Data n q) (F : Finset (BooleanFunction n)) : Prop where
  rank : (Witness.gram D F).rank = 1
  singleton : ∀ f, Cubature D F {f} (fun _ => (#F:ℂ))

theorem Collapse.free (h : Collapse D F) {X : Type*} [PseudoMetricSpace X] (a b : X) :
    sInf (networkPrices a b (Witness.gram D F)) = 0 ∧
    sInf (binaryNetworkPrices a b (Witness.gram D F)) = 0 := by
  rw [(optimal_networkPrice ..).csInf_eq,(optimal_binaryNetworkPrice ..).csInf_eq,twoSitePrice,h.rank]
  simp

theorem collapse (hF : F.Nonempty) {z : ℝ} (hz : 0 < z)
    (h : ∀ f U, D f U = z) : Collapse D F := by
  let A : Matrix (masks n q) Unit ℂ := Matrix.of fun _ _ => (#F:ℂ)
  let B : Matrix Unit (masks n q) ℂ := Matrix.of fun _ _ => (z:ℂ)
  have he : Witness.gram D F = A * B := by
    ext S T
    simp [Witness.gram,h,A,B,Matrix.mul_apply]
  constructor
  · have hu : (Witness.gram D F).rank ≤ 1 := by
      rw [he]
      exact (rank_le_shared_index A B).trans_eq rfl
    apply hu.antisymm
    by_contra! hh
    have hh' : (Witness.gram D F).rank = 0 := by omega
    have hc := carries_rank (Witness.gram D F)
    rw [hh'] at hc
    obtain ⟨U,V,hv⟩ := hc
    let a : masks n q := ⟨∅,by simp [masks]⟩
    have hx := congrArg (fun M => M a a) hv
    have hp : 0 < #F := card_pos.mpr hF
    simp [Witness.gram,h,Matrix.mul_apply,hp.ne',hz.ne'] at hx
  intro f S
  simp [h]

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H) (P : Place K)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (R : BooleanFunction n → ι → BooleanFunction n)

theorem even_collapse (he : Even (degree P / Nat.gcd H.index (degree P)))
    (hF : F.Nonempty) (q : ℕ) : Collapse (raw h s P R q) F :=
  collapse hF (by positivity) (even_return h s P R he q)

end Coherent.PlaceGram

end QGCT.Masking
