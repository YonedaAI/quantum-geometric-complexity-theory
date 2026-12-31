module

public import QGCT.Catalog.SATPathMoves
public import QGCT.Catalog.SATProduct

/-!
# Quadratic cost for accepting diagonal contradictions

Only one cheap accepting path per diagonal word is required. The
soundness condition is existential in the opposite direction. For
distinct names the machine cannot accept both mixed words. No time
or space bound is imposed on the other branches.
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

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

structure Diagonal (N : MultiTapeNTM k Bool Q) (p T S : ℕ) (R : Finset (Name d)) where
  runs : ∀ i : ↥R, Record N (sample p i.val i.val) T S
  sound : ∀ i j : ↥R, N.Accepts (sample p i.val j.val) →
    N.Accepts (sample p j.val i.val) → i = j

variable (H : Diagonal N p T S R)
include H

theorem Diagonal.injective (a : Position d) :
    Function.Injective (fun i : ↥R => (Split.side a i.val,(H.runs i).label (cut p a))) := by
  intro i j he
  obtain ⟨hs,hc⟩ := Prod.mk.inj he
  exact H.sound i j (mixed hs (H.runs i) (H.runs j) hc)
    (mixed hs.symm (H.runs j) (H.runs i) hc.symm)

variable [Finite Q]

theorem Diagonal.average (hh : 2^h ≤ R.card) :
    R.card * (8 * (h * (h-1))) ≤
      costBits k Q T S * ∑ i : ↥R, (H.runs i).steps := by
  let _ := Fintype.ofFinite Q
  have hu := card_canonicalSnapshot_lt_two_pow k (min S (k*(T+1))) Q
  have hb : 0 < costBits k Q T S := by
    have hs : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.size_pos.mpr (by omega)
    unfold costBits snapshotBitBudget
    omega
  have hv := aggregate (height_bound hh)
    (show 2^h ≤ Fintype.card ↥R by simpa using hh) hu hb H.injective
  rw [Fintype.card_coe] at hv
  exact hv.trans (Nat.mul_le_mul_left _ (sum_le_sum (fun i _ =>
    (H.runs i).crossings (cut_inj p))))

theorem Diagonal.product (hh : 2^h ≤ R.card) :
    8 * (h * (h-1)) ≤ costBits k Q T S * T := by
  apply Nat.le_of_mul_le_mul_left _ ((Nat.two_pow_pos h).trans_le hh)
  refine (H.average hh).trans ?_
  calc
    _ ≤ costBits k Q T S * ∑ _ : ↥R, T :=
      Nat.mul_le_mul_left _ (sum_le_sum (fun i _ => (H.runs i).steps_le))
    _ = _ := by rw [sum_const,card_univ,Fintype.card_coe,smul_eq_mul]; ring

theorem Diagonal.square (hh : 2^h ≤ R.card) :
    (16*(h-1))^2 ≤ 32 * (costBits k Q T S * T) := by
  calc
    _ = 32 * (8 * ((h-1)*(h-1))) := by ring
    _ ≤ 32 * (8 * (h*(h-1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le _ _)))
    _ ≤ _ := Nat.mul_le_mul_left _ (H.product hh)


end Paths

end QGCT.Catalog.Split
