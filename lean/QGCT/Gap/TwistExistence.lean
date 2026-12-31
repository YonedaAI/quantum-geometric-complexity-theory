module

public import QGCT.Gap.TwistTelescope

/-!
# One sequence forcing linear total error for every small budget

Count the possible descriptions consisting of the budget,
the terminal integer and the signed errors. Their number is
strictly smaller than the number of possible orientations,
even with the first orientation fixed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {r k b : ℕ}

abbrev Code (r : ℕ) := Fin (2^r+1) × Fin (2^r+1) × Short (Steps r) r

def Describes (d : Code r) (o : Mode (Steps r)) :=
  0 < d.1.val ∧
    2^(Steps r)*d.2.1.val + sumBits (fun i => (d.2.2.val (.inl i)).val) =
      d.1.val + d.1.val*total o + sumBits (fun i => (d.2.2.val (.inr i)).val)

theorem Describes.unique {d : Code r} {o p : Mode (Steps r)}
    (h : Describes d o) (g : Describes d p) : o = p := by
  have he := h.2.symm.trans g.2
  apply Twist.unique
  exact Nat.eq_of_mul_eq_mul_left h.1 (Nat.add_left_cancel (Nat.add_right_cancel he))

theorem describe (o : Mode (Steps r)) (hb : 0 < b) (hl : b ≤ 2^r)
    (z : Path (Steps r)) (hz : z 0 = b) (ht : z (Fin.last _) ≤ b) (he : error o b z ≤ r) :
    ∃ d : Code r, Describes d o := by
  have hc : (∑ i, excess o b z i) ≤ r := (mismatch_count o b z).le.trans he
  let v : Array (Steps r) r := fun i =>
    ⟨excess o b z i,Nat.lt_succ_of_le
      ((single_le_sum (f:=excess o b z) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hc)⟩
  exact ⟨(⟨b,Nat.lt_succ_of_le hl⟩,⟨z (Fin.last _),Nat.lt_succ_of_le (ht.trans hl)⟩,
    ⟨v,hc⟩),hb,balance o b z hz⟩

theorem few_codes (hr : 0 < r) : Fintype.card (Code r) < Fintype.card (Mode (16*r)) := by
  simp only [Code,Mode,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  have he : 2^r+1 ≤ 2^(r+1) := by
    have h : 0 < 2^r := by positivity
    rw [pow_succ]
    omega
  refine lt_of_le_of_lt (Nat.mul_le_mul he (Nat.mul_le_mul he (short_count hr))) ?_
  rw [← pow_add,← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

def chooseMode (o : Mode (16*r)) : Mode (Steps r) := Fin.cons false o

theorem choose_injective : Function.Injective (chooseMode (r:=r)) := by
  intro o p he
  funext i
  simpa [chooseMode] using congrFun he i.succ

structure Hard (r : ℕ) (o : Mode (Steps r)) : Prop where
  start : o 0 = false
  bound : ∀ b : ℕ, 0 < b → b ≤ 2^r → ∀ z : Path (Steps r),
    z 0 = b → z (Fin.last _) ≤ b → r < error o b z

theorem hard (hr : 0 < r) : ∃ o, Hard r o := by
  have he : ∃ o : Mode (16*r), ¬ ∃ d : Code r, Describes d (chooseMode (r:=r) o) := by
    by_contra! hh
    choose code hc using hh
    have hinj : Function.Injective code := by
      intro o p hop
      apply choose_injective (r:=r)
      exact (hc o).unique (hop.symm ▸ hc p)
    exact (few_codes hr).not_ge (Fintype.card_le_of_injective code hinj)
  obtain ⟨o,ho⟩ := he
  refine ⟨chooseMode o,by simp [chooseMode],?_⟩
  intro b hb hl z hz ht
  exact lt_of_not_ge fun hw => ho (describe _ hb hl z hz ht hw)

end QGCT.Gap.Cover.Separate.Lists.Dyadic.Twist
