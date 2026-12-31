module

public import QGCT.Gap.MaskDichotomy

/-!
# Eliminating all the mask bits

Each restriction removes at least three binary gates. A reversal
of the final output can be left to the end and paid for by a
fourth removed gate. All available wires independent of the mask
bits are retained, even constants.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Xor

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open BooleanSemantics

variable {f : Wire n} {p : Program signature (n+1) k}
  {t u w : Tap (n+1)} {v : Wire (n+1)} {c : Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def orient (c : Bool) (f : Wire n) : Wire n := fun x => c ^^ f x

@[simp] theorem orient_zero (f : Wire n) : orient false f = f := by
  funext x
  simp [orient]

theorem oriented (c : Bool) (hf : ¬ Static f) : ¬ Static (orient c f) := by
  rintro ⟨a,ha⟩
  refine hf ⟨c ^^ a,funext (fun x => ?_)⟩
  have h : (c ^^ f x) = a := congrFun ha x
  simp [← h]

theorem live (f : Wire n) : ¬ Static (balancedLift f) := by
  intro h
  exact output_toggles f (ground n) (by rw [static_normal h])

theorem live_iterate (hf : ¬ Static f) (m : ℕ) : ¬ Static (maskParity f m) := by
  cases m with
  | zero => exact hf
  | succ m => exact live _

def skip (f : Wire n) : (m : ℕ) → Wire (n+m)
  | 0 => f
  | m+1 => skip f m ∘ Fin.tail

theorem unpin {q : Program signature n r} (h : Carry (pin c) q (f ∘ Fin.tail)) :
    f ∈ available interpretation q := by
  have he : (f ∘ Fin.tail) ∘ pin c = f := by funext a; simp [pin]
  have hh : ¬ Flat (pin c) (f ∘ Fin.tail) ∨ Static (f ∘ Fin.tail) := by
    by_cases hs : Flat (pin c) (f ∘ Fin.tail)
    · have hu (a) : f a = f (ground n) := by simpa [pin] using hs a
      exact Or.inr ⟨f (ground n),funext (fun a => hu _)⟩
    exact Or.inl hs
  rw [← he]
  exact h hh

theorem choose_pin (hf : ¬ Static f) (hp : orient c (balancedLift f) ∈ available interpretation p) :
    ∃ b j, ∃ q : Program signature n j, orient b f ∈ available interpretation q ∧
      (∀ u, u ∘ Fin.tail ∈ available interpretation p → u ∈ available interpretation q) ∧
      j + 3 + b.toNat ≤ k ∧ q.cost bcost + 3 + b.toNat ≤ p.cost bcost ∧
      q.cost notCost ≤ p.cost notCost := by
  have he : orient c (balancedLift f) = balancedLift (orient c f) := by
    funext x
    simp [orient,balancedLift,Bool.xor_left_comm]
  rw [he] at hp
  have h := oriented c hf
  obtain ⟨a,ha⟩ : ∃ a, 3 + (a ^^ c).toNat ≤ (losses (pin a) p).card := by
    rcases dichotomy (target h hp) c with h₀|h₁
    · exact ⟨c,by simpa using h₀⟩
    exact ⟨!c,by simpa using h₁⟩
  obtain ⟨j,q,hq,hk,hb,ht⟩ := restrict (pin_minor a) p
  have hv := hq _ hp (Or.inl (output_live h a))
  have hm : balancedLift (orient c f) ∘ pin a = orient (a ^^ c) f := by
    funext x
    simp [pin,orient]
  rw [hm] at hv
  exact ⟨a ^^ c,j,q,hv,fun _ hu => unpin (hq _ hu),by omega,by omega,ht⟩

theorem recover_signed (hf : ¬ Static f) {p : Program signature (n+m) k}
    (hp : orient c (maskParity f m) ∈ available interpretation p) :
    ∃ b j, ∃ q : Program signature n j, orient b f ∈ available interpretation q ∧
      (∀ u, skip u m ∈ available interpretation p → u ∈ available interpretation q) ∧
      j + 3*m + b.toNat ≤ k + c.toNat ∧
      q.cost bcost + 3*m + b.toNat ≤ p.cost bcost + c.toNat ∧
      q.cost notCost ≤ p.cost notCost := by
  induction m generalizing k c with
  | zero => exact ⟨c,k,p,hp,fun _ h => h,le_rfl,le_rfl,le_rfl⟩
  | succ m ih =>
    obtain ⟨a,i,t,ht,hv,hk,hb,hn⟩ := choose_pin (live_iterate hf m) hp
    obtain ⟨b,j,q,hq,hu,hj,hb',hn'⟩ := ih ht
    exact ⟨b,j,q,hq,fun u h => hu u (hv _ h),by omega,by omega,hn'.trans hn⟩

theorem recover (hf : ¬ Static f) {p : Program signature (n+m) k}
    (hp : maskParity f m ∈ available interpretation p) :
    ∃ j, ∃ q : Program signature n j, f ∈ available interpretation q ∧
      (∀ u, skip u m ∈ available interpretation p → u ∈ available interpretation q) ∧
      j + 3*m ≤ k ∧ q.cost bcost + 3*m ≤ p.cost bcost ∧
      q.cost bcost + q.cost notCost + 3*m ≤ p.cost bcost + p.cost notCost ∧
      q.cost notCost ≤ p.cost notCost + 1 := by
  obtain ⟨b,j,q,hq,hu,hj,hb,hn⟩ := recover_signed hf (c:=false) (by rw [orient_zero]; exact hp)
    (p:=p)
  cases b with
  | false =>
    rw [orient_zero] at hq
    exact ⟨_,q,hq,hu,by omega,by omega,by omega,by omega⟩
  | true =>
    simp at hj hb
    obtain ⟨t,ht,hv,hw⟩ := Slices.Full.append q .not (fun _ => orient true f) (fun _ => hq)
    have he : applyGate .not (fun _ => orient true f) = f := by
      funext x
      change (!(true ^^ f x)) = f x
      simp
    rw [he] at hv
    have h₁ : t.cost bcost = q.cost bcost := hw _
    have h₂ : t.cost notCost = q.cost notCost + 1 := hw _
    exact ⟨_,t,hv,fun u h => ht (hu u h),by omega,by omega,by omega,by omega⟩

end QGCT.Gap.PairTests.Isolation.Xor
