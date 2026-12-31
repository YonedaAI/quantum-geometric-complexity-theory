module

public import QGCT.Masking.QueryVectorLadder

/-!
# Joint rank and exact residual network prices over every field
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

variable {K : Type*} [Field K] {r : ℕ} {φ : BitString j → BitString n}
    {F G : BitString n → BitString j} {U V : Payload j} {J : Encoder n j}

variable {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}

variable {Z : Fin (m+1) → BitString n → BitString j} {Y : BitString n → BitString w}

open QGCT.TensorPricing

theorem Ladder.block (K : Type*) [Field K] (h : Ladder φ k r T) (hφ : Function.Injective φ)
    (hZ : ∀ a, Z a ∘ φ = T a) (hn : 0<n) (he : b<a) (H L : Palette j k) (q : Mode)
    (hc : q.cost (coordinates Y) ≤ k) :
    DistanceMod r (table K (H.val ∘ Z a))
      ((table K (L.val ∘ Z b)).fromCols (table K Y)) :=
  (h.next _ _ he).1.distance K hφ (hZ _) (hZ _) H L hn q Y hc

theorem Ladder.difference (K : Type*) [Field K] (h : Ladder φ k r T)
    (hφ : Function.Injective φ) (hZ : ∀ a, Z a ∘ φ = T a) (hn : 0<n) (he : a≠b)
    (H L : Palette j k) (q : Mode) (hc : q.cost (coordinates Y) ≤ k) :
    DistanceMod r (table K (H.val ∘ Z a) - table K (L.val ∘ Z b)) (table K Y) := by
  rcases he.lt_or_gt with e|e
  · exact (h.block K hφ hZ hn e L H q hc).difference.reverse
  exact (h.block K hφ hZ hn e H L q hc).difference

theorem Ladder.full (K : Type*) [Field K] (h : Ladder φ k r T)
    (hφ : Function.Injective φ) (hZ : ∀ a, Z a ∘ φ = T a) (hn : 0<n) (ha : 0<a)
    (H : Palette j k) (q : Mode) (hc : q.cost (coordinates Y) ≤ k) :
    DistanceMod r (table K (H.val ∘ Z a)) (table K Y) :=
  (h.block K hφ hZ hn ha H (plain ..) q hc).drop

theorem Ladder.joint (K : Type*) [Field K] (h : Ladder φ k r T)
    (hφ : Function.Injective φ) (hZ : ∀ a, Z a ∘ φ = T a) (hn : 0<n)
    (ha : 0<a) (hb : 0<b) (he : a≠b) (H L : Palette j k) (q : Mode)
    (hc : q.cost (coordinates Y) ≤ k) :
    DistanceMod r ((table K (H.val ∘ Z a)).fromCols (table K (L.val ∘ Z b))) (table K Y) := by
  rcases he.lt_or_gt with e|e
  · exact ((h.block K hφ hZ hn e L H q hc).join (h.full K hφ hZ hn ha H q hc)).swap
  exact (h.block K hφ hZ hn e H L q hc).join (h.full K hφ hZ hn hb L q hc)

variable {X : Type*} [PseudoMetricSpace X] (s t : X)

theorem Ladder.difference_price (K : Type*) [Field K] (h : Ladder φ k r T)
    (hφ : Function.Injective φ) (hZ : ∀ a, Z a ∘ φ = T a) (hn : 0<n) (he : a≠b)
    (H L : Palette j k) (q : Mode) (hc : q.cost (coordinates Y) ≤ k) :
    IsLeast (residual s t r (table K (H.val ∘ Z a) - table K (L.val ∘ Z b)) (table K Y))
      (dist s t * bits j) := by
  simpa only [Fintype.card_fin] using (h.difference K hφ hZ hn he H L q hc).optimal s t

theorem Ladder.joint_price (K : Type*) [Field K] (h : Ladder φ k r T)
    (hφ : Function.Injective φ) (hZ : ∀ a, Z a ∘ φ = T a) (hn : 0<n)
    (ha : 0<a) (hb : 0<b) (he : a≠b) (H L : Palette j k) (q : Mode)
    (hc : q.cost (coordinates Y) ≤ k) :
    IsLeast (residual s t r ((table K (H.val ∘ Z a)).fromCols (table K (L.val ∘ Z b)))
      (table K Y)) (dist s t * bits (2*j)) := by
  simpa only [Fintype.card_sum,Fintype.card_fin,two_mul] using
    (h.joint K hφ hZ hn ha hb he H L q hc).optimal s t

theorem Ladder.network (K : Type*) [Field K] (h : Ladder J.embed k r T)
    (hn : 0<n) (a b : Fin (m+1)) (q : Mode) (hc : q.cost (coordinates Y) ≤ k) :
    IsLeast (residual s t r
      (table K (J.write (T a)) - table K (J.write (T b))) (table K Y))
      (if a=b then 0 else dist s t * bits j) := by
  by_cases he : a=b
  · rw [ite_eq_left he,he,sub_self]
    exact residual_zero s t r _
  rw [ite_eq_right he]
  exact h.difference_price s t K (Function.LeftInverse.injective J.section_id)
    (Z:=J.write ∘ T) (fun _ => J.recover _) hn he (plain ..) (plain ..) q hc

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
