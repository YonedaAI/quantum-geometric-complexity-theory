module

public import QGCT.Masking.QueryVectorGLUniversal

/-!
# One uniform conjugator, two sharp avoidance prices, and a cost barrier for general references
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


variable {E : Encoder n j} {T : Fin (m+1) → Payload j} {a b : Fin (m+1)} {r t : ℕ}
set_option synthInstance.maxSize 2048

theorem adjustable_transport (hE : E.Adjusts 3) (A B : Payload j) :
    ∃ U : GL V ℂ, PreservesCopy U.val ∧ UniformTransport h (E.write A) (E.write B) U := by
  obtain ⟨e,he⟩ := E.matches hE A B 1 (by decide) (fun _ => origin n)
  have hx (x) : E.write A x = E.write B (e x) := by
    simpa only [shift_comm _ (origin n),shift_origin] using he x 0
  refine ⟨_,tensor_permutation_preservesCopy Q e,fun d π γ => ?_⟩
  have ht := induced_probe_transport h d e (f:=π ∘ E.write A) (g:=π ∘ E.write B)
    (fun x => congrArg π (hx x)) γ
  dsimp only at ht
  rw [← ht,inv_mul_cancel_right]

theorem Family.uniform_assembly (hT : Family E t k r T) (he : a≠b)
    (hj : 0<j) (hk : 6*(j+1)≤k)
    {U : GL V ℂ} (hu : UniformTransport h (E.write (T a)) (E.write (T b)) U)
    {c : ℕ} {D : Matrix V V ℂ}
    (hd : Assembled (E.write (T a)) (E.write (T b)) k c D) :
    (1 - c * Real.sqrt (remainder n (r+1)^(H.index-k))) * ((2:ℝ)^n)^H.index ≤
      (c+1:ℝ)*(U.val-D).rank := by
  have hh := hT.assembly he hj hk (label_support h hu) hd
  rw [Fintype.card_fun,rows,Fintype.card_eq_nat_card (α:=Q),← Subgroup.index_eq_card] at hh
  push_cast at hh
  exact hh

theorem Family.alignment (hT : Family E t k r T) (hE : E.Adjusts 3)
    (he : a≠b) (hj : 0<j) (hk : 6*(j+1)≤k) :
    let F := E.write (T a)
    let G := E.write (T b)
    ∃ U : GL V ℂ, PreservesCopy U.val ∧ UniformTransport h F G U ∧
      IsLeast (avoidingRanks h F G U (fun _ => True)) (2^((n-j)*H.index)) ∧
      IsLeast (avoidingRanks h F G U (fun B => PreservesCopy B.val)) (2^(n*H.index-1)) ∧
      (∀ c : ℕ, ∀ D : Matrix V V ℂ, Assembled F G k c D →
        (1 - c * Real.sqrt (remainder n (r+1)^(H.index-k))) * ((2:ℝ)^n)^H.index ≤
        (c+1:ℝ)*(U.val-D).rank) ∧
      (∀ c : ℕ, Assembled F G k c U.val →
        1 ≤ (c:ℝ)^2 * remainder n (r+1)^(H.index-k)) := by
  obtain ⟨U,hc,hu⟩ := adjustable_transport h hE (T a) (T b)
  have hg := uniform_gap h hu hc (output_uniform hE (by decide) _) hj E.width_le
  refine ⟨U,hc,hu,hg.1,hg.2,fun _ _ hd => hT.uniform_assembly h he hj hk hu hd,?_⟩
  intro c hd
  have hh := hT.assembly_size he hj hk (label_support h hu) hd
  rwa [Fintype.card_eq_nat_card (α:=Q),← Subgroup.index_eq_card] at hh


end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
