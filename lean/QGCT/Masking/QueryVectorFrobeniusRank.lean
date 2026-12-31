module

public import QGCT.Masking.QueryVectorFrobeniusBlocks

/-!
# Tensor-induced rank separation for all low-cost auxiliary operators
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

theorem operators_pair (F : W → I → Bool) (G : W → L → Bool) :
    operators h s (parallelPair F G) = Sum.elim (operators h s F) (operators h s G) := by
  funext i
  cases i <;> rfl

theorem Ladder.frob_block (hT : Ladder φ k r T) (hφ : Function.Injective φ)
    (hZ : ∀ a, Z a ∘ φ = T a) (hn : 0<n) (he : b<a)
    (P R : Palette j k) (q : Mode) (hc : q.cost (coordinates Y) < k) :
    OperatorDistance (amplified (2^n) (Fintype.card Q) r)
      (operators h s (P.val ∘ Z a))
      (Sum.elim (operators h s (R.val ∘ Z b)) (operators h s Y)) := by
  have hx := hT.block ℂ hφ hZ hn he P R Mode.prices
    ((addTrue_cost q Y).trans hc)
  rw [← operators_pair,← rows]
  apply DistanceMod.frobenius
  rw [signs_pair,signs_table,signs_table,signs_table]
  apply signed_blocks
  apply hx.shrink
  rw [range_joint,range_joint]
  exact sup_le_sup le_rfl (addTrue_span Y)

theorem Ladder.frob_difference (hT : Ladder φ k r T) (hφ : Function.Injective φ)
    (hZ : ∀ a, Z a ∘ φ = T a) (hn : 0<n) (he : a≠b)
    (P R : Palette j k) (q : Mode) (hc : q.cost (coordinates Y) < k) :
    OperatorDistance (amplified (2^n) (Fintype.card Q) r)
      (fun i => operators h s (P.val ∘ Z a) i - operators h s (R.val ∘ Z b) i)
      (operators h s Y) := by
  rcases he.lt_or_gt with e|e
  · exact (hT.frob_block h s hφ hZ hn e R P q hc).difference.reverse
  exact (hT.frob_block h s hφ hZ hn e P R q hc).difference

theorem Ladder.frob_joint (hT : Ladder φ k r T) (hφ : Function.Injective φ)
    (hZ : ∀ a, Z a ∘ φ = T a) (hn : 0<n) (ha : 0<a) (hb : 0<b) (he : a≠b)
    (P R : Palette j k) (q : Mode) (hc : q.cost (coordinates Y) < k) :
    OperatorDistance (amplified (2^n) (Fintype.card Q) r)
      (Sum.elim (operators h s (P.val ∘ Z a)) (operators h s (R.val ∘ Z b)))
      (operators h s Y) := by
  have hx := hT.joint ℂ hφ hZ hn ha hb he P R Mode.prices
    ((addTrue_cost q Y).trans hc)
  rw [← operators_pair,← rows]
  apply DistanceMod.frobenius
  rw [signs_pair,signs_table,signs_table,signs_table,← signed_join]
  exact (hx.shrink (addTrue_span Y)).signed

theorem Ladder.rank_bound (hT : Ladder E.embed k r T) (hn : 0<n) (he : a≠b)
    (q : Mode) (hc : q.cost (coordinates Y) < k)
    (u : Fin j → ℂ) (hu : u ≠ 0) (v : Fin w → ℂ) :
    (2^n)^(H.index-1)*(r+1) ≤ (combination (fun i => operators h s (E.write (T a)) i -
      operators h s (E.write (T b)) i) u - combination (operators h s Y) v).rank := by
  have hh := hT.frob_difference h s (Function.LeftInverse.injective E.section_id)
    (Z:=E.write ∘ T) (fun _ => E.recover _) hn he (plain ..) (plain ..) q hc u hu v
  rw [amplified,Fintype.card_eq_nat_card,← Subgroup.index_eq_card] at hh
  exact Nat.le_of_pred_lt hh

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
