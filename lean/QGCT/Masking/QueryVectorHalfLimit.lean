module

public import QGCT.Masking.QueryVectorDegreeTwo

/-!
# The exact asymptotic optimum for binary transport is one half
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

open FiniteField QGCT.Langlands QGCT.Langlands.Arithmetic
open scoped Topology

namespace Fiber

variable (K : Type*) [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p]

variable {N r c : ℕ} {E : Encoder n j} {π σ : BooleanFunction j}
    {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}
set_option synthInstance.maxSize 2048

theorem half_limit {z : ℕ → ℕ}
    (hl : ∀ d, shortfall ((2^n)^(d+1)) (z d) ^ 2 ≤ remainder n (r+1)^(d+1-k))
    (hu : ∀ d, 2*z d ≤ (2^n)^(d+1)) :
    Tendsto (fun d => (z d : ℝ) / ((2:ℝ)^n)^(d+1)) atTop (𝓝 (1/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨d₀,hd⟩ := shortfall_bound n r (show 0<1-2*x by linarith)
    filter_upwards [eventually_ge_atTop (k+d₀)] with d hd'
    have he := hd (d+1) k ((2^n)^(d+1)) (z d) (by omega) (by positivity) (hl d)
    push_cast at he
    rw [lt_div_iff₀ (by positivity)]
    linarith
  intro x hx
  apply Eventually.of_forall
  intro d
  apply lt_of_le_of_lt _ hx
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm _ (2:ℝ)]
  exact_mod_cast hu d

theorem Family.binary_limit (hT : Family E c k r T) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (hσ : σ ∈ decoders j (2^(j-1)) k)
    {f g : BooleanFunction n} (e : Equiv.Perm (BitString n)) (hm : ∀ x, f x = g (e x))
    (hx : Noise.edits (π ∘ E.write (T a)) f + Noise.edits (σ ∘ E.write (T b)) g ≤ r)
    (q : Mode) :
    Tendsto (Fiber.normalized K p q k f g) atTop (𝓝 (1/2)) := by
  let l := Noise.edits (π ∘ E.write (T a)) f + Noise.edits (σ ∘ E.write (T b)) g
  have ht (d : ℕ) :
      let z := sInf (chain K p q k f g d)
      shortfall ((2^n)^(d+1)) z ^ 2 ≤ remainder n (r-l+1)^(d+1-k) ∧
      2*z ≤ (2^n)^(d+1) := by
    have hh := (hT.benchmark_bounds (orderTwo_even K p d) he hπ hσ e hm
      (Fintype.equivFin _) q).2
    rw [orderTwo_index] at hh
    have hl : r-l+1 = r+1-l := by unfold l;omega
    rw [hl]
    exact ⟨hh.1,hh.2.trans (Nat.sub_le ..)⟩
  exact half_limit (z:=fun d => sInf (chain K p q k f g d)) (r:=r-l) (k:=k)
    (fun d => (ht d).1) (fun d => (ht d).2)

theorem Family.common_limit {x y δ : ℝ}
    (hT : Family E c k r T) (hE : Bundle d x ε y δ E) (he : a ≠ b)
    (hπ : π ∈ decoders j (2^(j-1)) k) (q : Mode) :
    Tendsto (Fiber.normalized K p q k (π ∘ E.write (T a)) (π ∘ E.write (T b)))
      atTop (𝓝 (1/2)) := by
  obtain ⟨e,hh⟩ := (hE.pairwise (T a) (T b)).synchronous 1 (by decide) (fun _ => origin n)
  refine hT.binary_limit K p he hπ hπ e (fun x => congrArg π ?_) (by simp [Noise.edits]) q
  simpa only [shift_comm _ (origin n),shift_origin] using hh x 0

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
