module

public import QGCT.Gap.MaskBatch
public import QGCT.BooleanSemantics.MaskedProfiles

/-!
# Exact disagreement with parity on the new bits

A block has exactly 26 rejecting rows out of 128. Disjoining
blocks multiplies the rejection count and adding mask bits
doubles the absolute disagreement once per bit.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {U : Pool n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def rejected (f : Wire n) := #{x | f x = false}
def distance (f g : Wire n) := #{x | f x ≠ g x}

set_option maxHeartbeats 1000000 in
theorem rejected_seven : rejected seven = 26 := by decide

theorem rejected_le (f : Wire n) : rejected f ≤ 2^n := by
  simpa [rejected,BitString] using card_filter_le univ (fun x => f x = false)

theorem rejected_balanced {g : Wire (n+1)} (hg : IsBalancedTable g) : rejected g = 2^n := by
  have hh := card_filter_add_card_filter_not (s:=univ) (fun x => g x = true)
  have hc : (univ : Finset (BitString (n+1))).card = 2^(n+1) := by simp [BitString]
  rw [hc,pow_succ] at hh
  simp only [Bool.not_eq_true] at hh
  unfold rejected
  unfold IsBalancedTable at hg
  omega

theorem reinstall (e : Vertex ⊕ Fin r ≃ Fin n) (x : BitString n) :
    install e (left e x) (right e x) = x := by
  funext i
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j <;> simp [left,right]

theorem rejected_joined (e : Vertex ⊕ Fin r ≃ Fin n) (g : Wire r) :
    rejected (joined e g) = 26 * rejected g := by
  rw [← rejected_seven,rejected,rejected,rejected,← card_product]
  apply card_bij (fun x _ => (left e x,right e x))
  · intro x hx
    simpa [joined] using hx
  · intro x _ y _ he
    exact (reinstall e x).symm.trans
      ((congrArg (fun z => install e z.1 z.2) he).trans (reinstall e y))
  rintro ⟨p,a⟩ h
  exact ⟨install e p a,by simpa using h,by simp⟩

theorem rejected_chain (f : Wire n) (m : ℕ) :
    rejected (chain f m) = 26^m * rejected f := by
  induction m with
  | zero => simp [chain]
  | succ m ih =>
    rw [chain,rejected_joined,ih,pow_succ]
    ring

theorem distance_lift (f g : Wire n) :
    distance (balancedLift f) (balancedLift g) = 2 * distance f g := by
  have hb : (univ : Finset Bool).card = 2 := by decide
  rw [← hb,distance,distance,← card_product]
  apply card_bij (fun x _ => (x 0,Fin.tail x))
  · intro x hx
    simpa [balancedLift] using hx
  · intro x _ y _ he
    exact (Fin.cons_self_tail x).symm.trans
      ((congrArg (fun z : Bool × BitString n => pin z.1 z.2) he).trans (Fin.cons_self_tail y))
  rintro ⟨b,x⟩ h
  exact ⟨Fin.cons b x,by simpa using h,by simp⟩

theorem distance_mask (f g : Wire n) (m : ℕ) :
    distance (maskParity f m) (maskParity g m) = 2^m * distance f g := by
  induction m with
  | zero => simp [maskParity]
  | succ m ih =>
    rw [maskParity_step,maskParity_step,distance_lift,ih,pow_succ]
    ring

def hard (f : Wire n) (m r : ℕ) := maskParity (chain f m) r
def easy (n m r : ℕ) := maskParity (fun _ : BitString (n+7*m) => true) r

theorem hard_distance (f : Wire n) (m r : ℕ) :
    distance (hard f m r) (easy n m r) = 2^r * (26^m * rejected f) := by
  rw [hard,easy,distance_mask]
  rw [← rejected_chain]
  simp [distance,rejected]

end QGCT.Gap.PairTests.Isolation.Xor
