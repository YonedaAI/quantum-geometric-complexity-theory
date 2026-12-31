module

public import QGCT.Catalog.SATCoinPanel

/-!
# Correlation on ordinary fair flips, one cut at a time

The table coupling depends on the cut. Both sides of the inequality
are sums of functions of one trajectory, so each side can be returned
to ordinary coin space before different cuts are combined.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Coins

open Parity

variable {P : MultiTapePTM k Bool Q} {q j a : ℕ}

def credit (P : MultiTapePTM k Bool Q) (p q : ℕ) (z : Point d) (u : BitString T) : ℝ :=
  if result P p q z u = [target z] then 1 else -1

def charge (P : MultiTapePTM k Bool Q) (S : ℕ) (r : Mark p q) (z : Point d)
    (u : BitString T) :=
  costBits k Q T S * (transcript P r z u).length

theorem integrate {I : Type} [Fintype I] (P : MultiTapePTM k Bool Q)
    (w : I → List Bool) (p : ℕ) (f g : I → BitString T → ℝ)
    (h : ∀ σ : Table T,
      ∑ i, f i (draw P p (P.toNTM.initCfg (w i)) σ) ≤
      ∑ i, g i (draw P p (P.toNTM.initCfg (w i)) σ)) :
    ∑ i, ∑ u, f i u ≤ ∑ i, ∑ u, g i u := by
  have hs := sum_le_sum (s := univ) (fun σ _ => h σ)
  conv at hs => lhs; rw [sum_comm]
  conv at hs => rhs; rw [sum_comm]
  simp only [sum_draw,← mul_sum] at hs
  exact le_of_mul_le_mul_left hs (by positivity)

variable (H : Bounds P d p q T S) (r : Mark p q)
include H

theorem Bounds.gain (σ : Table T) (z : Point d) :
    (H.records r σ).gain z = credit P p q z (trial P r σ z) := by
  rw [Records.gain,score_eq,credit]
  change (if valid (result P p q z (trial P r σ z)) then
    (if bit (result P p q z (trial P r σ z)) = target z then (1:ℝ) else -1)
    else -1) = _
  generalize result P p q z (trial P r σ z) = o
  by_cases h : valid o
  · rw [ite_eq_left h]
    exact if_congr (by conv_rhs => lhs; rw [show o = [bit o] from h]
                       simp) rfl rfl
  have hn : o ≠ [target z] := by
    rintro rfl
    exact h (by cases target z <;> simp [valid,bit])
  rw [ite_eq_right h,ite_eq_right hn]

variable [Finite Q]

theorem Bounds.table (σ : Table T) (hj : 0 < j) (ha : j+2*a ≤ d) :
    ∑ z : Point d, (j : ℝ) * (credit P p q z (trial P r σ z) - 1 / 2^a) ≤
      ∑ z : Point d, (charge P S r z (trial P r σ z) : ℝ) := by
  let _ := Fintype.ofFinite Q
  have hb : 0 < costBits k Q T S := by
    have hs : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.size_pos.mpr (by omega)
    unfold costBits snapshotBitBudget
    omega
  simp only [← H.gain r σ]
  refine (H.records r σ).pressure (card_canonicalSnapshot_lt_two_pow _ _ _) hb hj ha
    (fun z => charge P S r z (trial P r σ z)) ?_
  intro z hz
  change costBits k Q T S * (pack _ (transcript P r z (trial P r σ z))).length ≤ _
  rw [pack_length (H.fits r z _ hz)]
  exact le_rfl

theorem Bounds.ordinary (hj : 0 < j) (ha : j+2*a ≤ d) :
    ∑ z : Point d, ∑ u : BitString T, (j : ℝ) * (credit P p q z u - 1 / 2^a) ≤
      ∑ z : Point d, ∑ u : BitString T, (charge P S r z u : ℝ) :=
  integrate P (input p q) (Parity.cut d r)
    (fun z u => j * (credit P p q z u - 1 / 2^a))
    (fun z u => charge P S r z u) (fun σ => H.table r σ hj ha)


end Coins

end QGCT.Catalog.Split
