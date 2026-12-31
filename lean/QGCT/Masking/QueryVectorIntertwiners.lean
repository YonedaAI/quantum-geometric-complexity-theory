module

public import QGCT.Masking.QueryVectorDisplacement

/-!
# Simultaneous conjugacy with large distance to every commuting matrix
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

variable {r : ℕ} {φ : BitString j → BitString n} {E : Encoder n j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}
    {Z : Fin (m+1) → BitString n → BitString j} {Y : BitString n → BitString w}

local notation "V" => (Q → BitString n)

theorem Synchronous.frobenius {F G : BitString n → BitString j} (hF : Synchronous 3 F G) :
    ∃ U : GL V ℂ, PreservesCopy U.val ∧
      ∀ i, U.val * operators h s F i * (U⁻¹).val = operators h s G i := by
  obtain ⟨e,he⟩ := hF 1 (by decide) (fun _ => origin n)
  have hp (x : BitString n) : F x = G (e x) := by
    simpa only [shift_comm _ (origin n),shift_origin] using he x 0
  refine ⟨_,tensor_permutation_preservesCopy _ e,fun i => ?_⟩
  exact congrArg Units.val (induced_probe_transport h s e
    (f:=fun x => F x i) (g:=fun x => G x i) (fun x => congrFun (hp x) i) (frob K p l))

/-- Even allowing an arbitrary linear combination of cheap auxiliary
operators as a correction, displacement from a commuting matrix and
intertwining error cannot both be small in rank. -/
theorem Ladder.tradeoff (hT : Ladder E.embed k r T) (hn : 0<n) (he : a≠b)
    (q : Mode) (hc : q.cost (coordinates Y) < k)
    (u : Fin j → ℂ) (hu : u ≠ 0) (v : Fin w → ℂ)
    (U : GL V ℂ) (C : Matrix V V ℂ)
    (hC : combination (operators h s (E.write (T a))) u * C =
      C * combination (operators h s (E.write (T a))) u) :
    let A := combination (operators h s (E.write (T a))) u
    let B := combination (operators h s (E.write (T b))) u
    (2^n)^(H.index-1)*(r+1) ≤ 2*(U.val-C).rank +
      (U.val*A*(U⁻¹).val - (B+combination (operators h s Y) v)).rank := by
  have ht := hT.rank_bound h s hn he q hc u hu v
  rw [combination_sub,sub_sub] at ht
  exact ht.trans (movement_error _ _ C U hC)

theorem Ladder.intertwiner (hT : Ladder E.embed k r T) (hn : 0<n) (hk : 0<k)
    (he : a≠b) (U : GL V ℂ)
    (hU : ∀ i, U.val * operators h s (E.write (T a)) i * (U⁻¹).val =
      operators h s (E.write (T b)) i)
    (u : Fin j → ℂ) (hu : u ≠ 0) (C : Matrix V V ℂ)
    (hC : combination (operators h s (E.write (T a))) u * C =
      C * combination (operators h s (E.write (T a))) u) :
    (2^n)^(H.index-1)*(r+1) ≤ 2*(U.val-C).rank := by
  have hx : Mode.gates.cost (coordinates (id : BitString n → BitString n)) < k := by
    change poolCost (inputs (U:=Bool) n) < k
    rwa [show poolCost (inputs (U:=Bool) n) = 0 from (optimalPrice n).free]
  have ht := hT.tradeoff h s hn he Mode.gates hx u hu 0 U C hC
  have hc := conjugate_combination U hU u
  dsimp only at ht
  rw [hc,show combination (operators h s (id : BitString n → BitString n)) 0 = 0 by
    simp [combination],add_zero,sub_self,Matrix.rank_zero,add_zero] at ht
  exact ht

theorem Ladder.transport {x y ε δ : ℝ} (hT : Ladder E.embed k r T)
    (hE : Bundle d x ε y δ E) (hn : 0<n) (hk : 0<k) (he : a≠b) :
    let A := operators h s (E.write (T a))
    let B := operators h s (E.write (T b))
    (∃ U : GL V ℂ, PreservesCopy U.val ∧ ∀ i, U.val * A i * (U⁻¹).val = B i) ∧
    ∀ U : GL V ℂ, (∀ i, U.val * A i * (U⁻¹).val = B i) →
      ∀ u, u≠0 → ∀ C, combination A u*C=C*combination A u →
        (2^n)^(H.index-1)*(r+1) ≤ 2*(U.val-C).rank :=
  ⟨(hE.pairwise _ _).synchronous.frobenius h s,hT.intertwiner h s hn hk he⟩

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
