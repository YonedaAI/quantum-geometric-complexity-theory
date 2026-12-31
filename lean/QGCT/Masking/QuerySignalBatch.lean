module

public import QGCT.Masking.QuerySignalProjection
public import QGCT.Voting.Batch

/-!
# Shared recovery for every finite batch and limiting submodular price
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

variable {e : ℕ → ℝ}

variable {E₀ E₁ : Gauge}

open Noise (oneBit)

variable {V₀ : ℕ → ℝ}

open Cslib.Circuits

variable (J : Template n j)

open QGCT.Batch

variable {w : ℕ}

theorem batch_mono {S T : Pool n} (h : S ⊆ T) (w : ℕ) : batchCost S w ≤ batchCost T w := by
  obtain ⟨A,hA,ht⟩ := batchCost_spec T w
  exact batchCost_le ⟨A,hA,fun _ hx => h.trans (ht _ hx)⟩

theorem batch_price_add {S : Pool n} {T : Pool m} (k : ℕ)
    (h : ∀ w, batchCost S w ≤ batchCost T w + w*k) :
    maximumPrice S ≤ maximumPrice T + k := by
  apply le_of_tendsto_of_tendsto (average_tendsto_price S)
    ((average_tendsto_price T).add_const (k:ℝ))
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hp : (0:ℝ) < w := by exact_mod_cast (show 0 < w from hw)
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne',mul_comm (k:ℝ)]
  exact_mod_cast h w

theorem Wiring.batch {φ : BitString n → BitString j} (h : Wiring φ) (S : Pool j) (w : ℕ) :
    batchCost ((fun u => u ∘ φ) '' S) w ≤ batchCost S w + w := by
  apply (batch_substitution φ S w).trans
  rw [add_comm]
  exact Nat.add_le_add_left ((batchCost_upper _ _).trans (by simpa using Nat.mul_le_mul_left w h.cost)) _

theorem Template.batch_lower (S : Pool j) (w : ℕ) :
    batchCost S w ≤ batchCost (J.write '' S) w + w := by
  have hh := J.embed_wire.batch (J.write '' S) w
  rwa [Set.image_image,show (fun u => J.write u ∘ J.embed) = id from funext J.recover,
    Set.image_id] at hh

theorem Template.price_lower (S : Pool j) :
    maximumPrice S ≤ maximumPrice (J.write '' S) + 1 := by
  simpa using batch_price_add (S:=S) (T:=J.write '' S) 1 (by simpa using J.batch_lower S)

theorem Template.pool_lower (S : Pool j) : poolCost S ≤ poolCost (J.write '' S) + 1 := by
  simpa only [batchCost_one] using J.batch_lower S 1

end Coherent.Quotients.Fusion

end QGCT.Masking
