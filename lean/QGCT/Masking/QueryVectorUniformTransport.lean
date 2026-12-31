module

public import QGCT.Masking.QueryVectorTransportBound

/-!
# Unconditional simultaneous transport and its separation from cheap permutations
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

variable {I L W : Type*} [Fintype W] [DecidableEq W]
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {l : ℕ} [NeZero l] {H : Subgroup (Gal(Extension K p l / K))}
    [Fintype (Gal(Extension K p l / K) ⧸ H)] [DecidableEq (Gal(Extension K p l / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s : CosetSection H)

local notation "Q" => Gal(Extension K p l / K) ⧸ H

variable (t : CosetSection H)

local notation "V" => (Q → BitString n)
variable {r : ℕ} {E : Encoder n j} {T : Fin (m+1) → Payload j}
    {a b : Fin (m+1)} {π σ : BooleanFunction j}

set_option synthInstance.maxSize 1024

variable {N : ℕ}

variable {F G : BitString n → BitString j}

/-- The same isomorphism intertwines every single-site Boolean readout,
for every Galois element and every common choice of coset section. -/
def UniformTransport (F G : BitString n → BitString j) (U : GL V ℂ) :=
  ∀ (s : CosetSection H) (π : BooleanFunction j) (γ : Gal(Extension K p l / K)),
    U * s.induce (probeParameter h (π ∘ F)) γ =
      s.induce (probeParameter h (π ∘ G)) γ * U

theorem Synchronous.uniform (hF : Synchronous d F G) (hd : 1≤d) :
    ∃ U : GL V ℂ, PreservesCopy U.val ∧ UniformTransport h F G U := by
  obtain ⟨e,he⟩ := hF 1 hd (fun _ => origin n)
  have hp (x : BitString n) : F x = G (e x) := by
    simpa only [shift_comm _ (origin n),shift_origin] using he x 0
  refine ⟨_,tensor_permutation_preservesCopy _ e,fun s π γ => ?_⟩
  have ht := induced_probe_transport h s e
    (f:=π ∘ F) (g:=π ∘ G) (fun x => congrArg π (hp x)) γ
  dsimp only at ht
  rw [← ht,inv_mul_cancel_right]

theorem TransferFamily.uniform_bound (hT : TransferFamily E k r T)
    (hj : 0<j) (hk : 6*(j+1)≤k) (he : a ≠ b)
    (U : GL V ℂ) (hU : UniformTransport h (E.write (T a)) (E.write (T b)) U)
    (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k) :
    r < 2*(U.val - basisMap ℂ ρ).rank := by
  let s := CosetSection.chosen H
  let π : BooleanFunction j := fun x => x ⟨0,hj⟩
  have hπ : π ∈ decoders j (2^(j-1)) k :=
    (Component.coord _).mem hj le_rfl hk
  exact hT.exact_bound h s s (hj.trans_le E.width_le) he hπ hπ ρ A B q hc U.val
    (congrArg Units.val (hU s π (frob K p l)))

theorem TransferFamily.simultaneous {x y δ : ℝ}
    (hT : TransferFamily E k r T) (hE : Bundle d x ε y δ E)
    (hj : 0<j) (hk : 6*(j+1)≤k) (he : a ≠ b) :
    ∃ U : GL V ℂ, PreservesCopy U.val ∧
      UniformTransport h (E.write (T a)) (E.write (T b)) U ∧
      ∀ (N : ℕ) (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode),
        q.cost (coordinates (packedPermutation A B ρ)) ≤ k →
          r < 2*(U.val - basisMap ℂ ρ).rank := by
  obtain ⟨U,hc,hU⟩ := (hE.pairwise (T a) (T b)).synchronous.uniform h (by decide)
  exact ⟨U,hc,hU,fun _ => hT.uniform_bound h hj hk he U hU⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
