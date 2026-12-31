module

public import QGCT.Masking.QueryVectorSiteAgreement

/-!
# Normalized distance approaches one half uniformly in all large tensor indices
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


variable {N r c : ℕ} {E : Encoder n j} {π σ : BooleanFunction j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}
set_option synthInstance.maxSize 2048

theorem shortfall_bound (n r : ℕ) (hε : 0<ε) :
    ∃ d₀ : ℕ, ∀ d k D c : ℕ, k+d₀ ≤ d → 0<D →
      shortfall D c ^ 2 ≤ remainder n (r+1)^(d-k) →
      (1-ε)*D < 2*(c:ℝ) := by
  obtain ⟨d₀,hd₀⟩ := exists_pow_lt_of_lt_one (show 0<ε^2 by positivity) (remainder_lt n r)
  refine ⟨d₀,fun d k D c hd hD h => ?_⟩
  have ht := (h.trans (pow_le_pow_of_le_one (remainder_nonneg ..) (remainder_le ..)
    (show d₀≤d-k by omega))).trans_lt hd₀
  have he : shortfall D c < ε := by nlinarith
  have hu := (div_lt_iff₀ (by positivity : 0<(D:ℝ))).mp he
  have hx : (D:ℝ) ≤ ((D-2*c:ℕ):ℝ) + 2*c := by exact_mod_cast (show D≤D-2*c+2*c by omega)
  linarith

theorem Family.uniform_decay (hT : Family E c k r T) (he : a ≠ b)
    (hj : 0<j) (hk : 6*(j+1)≤k) (ρ : Equiv.Perm V)
    (A B : Q × Fin n ≃ Fin N) (q : Mode)
    (hc : q.cost (coordinates (packedPermutation A B ρ)) ≤ k)
    (U : GL V ℂ) (hU : UniformTransport h (E.write (T a)) (E.write (T b)) U) :
    shortfall ((2^n)^H.index) (U.val - basisMap ℂ ρ).rank ^ 2 ≤
      remainder n (r+1) ^ (H.index-k) := by
  have hh := hT.normalized he hj hk ρ A B q hc U.val (label_support h hU)
  rw [Fintype.card_fun,rows,Fintype.card_eq_nat_card (α:=Q),← Subgroup.index_eq_card] at hh
  exact hh

/-- A common isomorphism exists, but every such isomorphism is
separated in rank from every affordable permutation of the tensor rows. -/
theorem Family.long_orbit {x y δ : ℝ} (hT : Family E c k r T) (hE : Bundle d x ε y δ E)
    (hj : 0<j) (hk : 6*(j+1)≤k) (he : a ≠ b) :
    ∃ U : GL V ℂ, PreservesCopy U.val ∧
      UniformTransport h (E.write (T a)) (E.write (T b)) U ∧
      ∀ (N : ℕ) (ρ : Equiv.Perm V) (A B : Q × Fin n ≃ Fin N) (q : Mode),
        q.cost (coordinates (packedPermutation A B ρ)) ≤ k →
          shortfall ((2^n)^H.index) (U.val - basisMap ℂ ρ).rank ^ 2 ≤
            remainder n (r+1) ^ (H.index-k) := by
  obtain ⟨U,hc,hU⟩ := (hE.pairwise (T a) (T b)).synchronous.uniform h (by decide)
  exact ⟨U,hc,hU,fun _ ρ A B q hh => hT.uniform_decay h he hj hk ρ A B q hh U hU⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
