module

public import QGCT.Masking.QueryVectorPanelGrid

/-!
# A common rank interval for arbitrary uniform arithmetic transports and a copy witness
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


open Tilt

variable {M : Finset (BitString j)} {E : Encoder n j} {C : Sheets E w}
    {u t : ℕ} {π σ : BooleanFunction j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}

set_option synthInstance.maxSize 4096

variable {N z : ℕ}
    {A : (Gal(Extension K p l / K) ⧸ H) × Fin n ≃ Fin N} {q : Mode}

theorem Spread.benchmark_lower (hT : Spread C M d k t u T)
    (hC : Calibrated j t u) (he : a≠b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    (hz : z ∈ benchmark h A q k (π ∘ E.write (T a)) (σ ∘ E.write (T b))) :
    (1-deficit n j w t H.index)*(H.index*(2:ℝ)^scale n j w H.index) ≤ z := by
  obtain ⟨U,ρ,B,hU,hρ,rfl⟩ := hz
  have hh := hT.distance he hπ hσ ρ A B q hρ (label_support h hU)
  rw [Fintype.card_eq_nat_card (α:=Q),← Subgroup.index_eq_card] at hh
  have ha : 2^(w+j) ≤ 2^n := by
    rw [← C.total,← rows]
    exact card_le_univ _
  exact hC.frac ha (scale_lower ha hh)

omit [Fintype Q] [DecidableEq Q] in
theorem Spread.benchmark_upper (hT : Spread C M d k t u T)
    (hC : Calibrated j t u) (he : a≠b)
    (hπ : π ∈ decoders j (2^(j-1)) k)
    (hz : 2*z ≤ (2^n)^H.index -
      (2^n-Noise.edits (π ∘ E.write (T a)) (π ∘ E.write (T b)))^H.index) :
    z ≤ H.index*2^scale n j w H.index := by
  refine scale_upper hC.wide ?_ (Noise.edits_le ..) hz
  apply (Nat.mul_le_mul_left 2 (hT.diagonal he hπ)).trans
  rw [mul_left_comm,pow_add]
  exact Nat.mul_le_mul_left _ hC.aperture

theorem Spread.rank_interval (hT : Spread C M d k t u T)
    {s : ℕ} {x y δ : ℝ} (hE : Bundle s x ε y δ E)
    (hC : Calibrated j t u) (he : a≠b) (hπ : π ∈ decoders j (2^(j-1)) k)
    (A : Q × Fin n ≃ Fin N) (q : Mode) :
    let f := π ∘ E.write (T a)
    let g := π ∘ E.write (T b)
    let S := benchmark h A q k f g
    IsLeast S (sInf S) ∧
      (1-deficit n j w t H.index)*(H.index*(2:ℝ)^scale n j w H.index) ≤ sInf S ∧
      ∃ U : GL V ℂ, PreservesCopy U.val ∧ UniformTransport h (scalar f) (scalar g) U ∧
        (U.val-1).rank ∈ S ∧ (U.val-1).rank ≤ H.index*2^scale n j w H.index := by
  obtain ⟨e,hh⟩ := (hE.pairwise (T a) (T b)).synchronous 1 (by decide) (fun _ => origin n)
  let f := π ∘ E.write (T a)
  let g := π ∘ E.write (T b)
  have hm (z) : f z = g (e z) := by
    apply congrArg π
    simpa only [shift_comm _ (origin n),shift_origin] using hh z 0
  obtain ⟨U,hcu,hU,hr⟩ := binary_optimum h e hm
  have hz : (U.val - 1).rank ∈ benchmark h A q k f g := by
    refine ⟨U,1,A,hU,by rw [identity_free];omega,?_⟩
    change (U.val - basisMap ℂ id).rank = _
    rw [basisMap_id]
  have hs := Nat.sInf_mem (show (benchmark h A q k f g).Nonempty from ⟨_,hz⟩)
  exact ⟨⟨hs,fun _ h' => Nat.sInf_le h'⟩,hT.benchmark_lower h hC he hπ hπ hs,
    U,hcu,hU,hz,hT.benchmark_upper hC he hπ hr.le⟩


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
