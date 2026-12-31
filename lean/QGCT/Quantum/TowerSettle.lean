module

public import QGCT.Quantum.TowerRenew

/-!
# Amortizing the deficit from seven halves
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l P : ℕ} {C : Circuit signature (m*m) 1}
    {S X : Finset (Fin (m*m))} {h : Fin C.size}
    {H F : Finset (Fin m)}
    {π : BitString (m*m) → Prop}

open scoped Classical

variable {D : Frame C (allowed F) π} {r J p : ℕ}

def surcharge (k r A H G m : ℕ) :=
  21*k*r*A ≤ 6*k*r*H + 64*k*H + r*(300000*G+45000*(m*m))

/-- Each unit of defect from the restoration price forces a
proportional number of fresh transmissions. Their gate payments
are charged once across all rounds. -/
theorem settle {a b c u v w G k r t m S N : ℕ}
    (hprice : 2*v+7*a ≤ 2*u+7*b) (hv : v ≤ u) (hw : w ≤ v)
    (hshape : 11*k*b ≤ 3*k*v + 8*k*S + 150000*G + 22000*k)
    (hactive : b ≤ c + 2*t*m) (hissue : 4*w+S ≤ 4*v+2*t*m+4*N)
    (h₁ : k ≤ m*m) (h₂ : k*(r+1)*t*m ≤ m*m) (h₃ : k*N ≤ m*m)
    (ih : surcharge k r c w G m) : surcharge k (r+1) a u G m := by
  unfold surcharge at *
  linarith only [Nat.mul_le_mul_left (3*k*(r+1)) hprice,
    Nat.mul_le_mul_left (64*k) hv,Nat.mul_le_mul_left (6*k*r) hw,
    hshape,Nat.zero_le (k*b),Nat.mul_le_mul_left (21*k*r) hactive,
    Nat.mul_le_mul_left (16*k) hissue,h₁,h₂,h₃,ih,Nat.zero_le (k*t*m),
    Nat.zero_le (m*m)]

def quota (k K : ℕ) := K + 2*pathBudget (k*K) K

def floorSize (k l K d : ℕ) :=
  let t := quota k K
  let s := size (spread d l t) t
  K + room (request k K) + s + d + t + count s t + 1

def radius (k l : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r+1, P =>
    let K := canopyBound k P
    floorSize k l K (radius k l r (budget (k*K) K (quota k K)))

def enough (m k r J : ℕ) := J+J ≤ m ∧ k*(r+1)*(J+1) ≤ m

lemma enough.next (h : enough m k (r+1) J) (hd : d ≤ J) : enough m k r d := by
  obtain ⟨h₁,h₂⟩ := h
  exact ⟨by omega,(Nat.mul_le_mul (Nat.mul_le_mul_left k (by omega : r+1 ≤ r+1+1))
    (Nat.succ_le_succ hd)).trans h₂⟩

lemma enough.bill (h : enough m k (r+1) J) (ht : t ≤ J) :
    k*(r+1)*t*m ≤ m*m :=
  Nat.mul_le_mul_right m ((Nat.mul_le_mul
    (Nat.mul_le_mul_left k (show r+1 ≤ r+1+1 by omega)) (ht.trans (Nat.le_succ J))).trans h.2)

lemma enough.reserve (h : enough m k (r+1) J) (hm : 1 ≤ m)
    (hc : count (size (spread d l t) t) t ≤ J) :
    k*poolSize d l t m ≤ m*m := by
  have hu : k*(count (size (spread d l t) t) t+1) ≤ m :=
    (Nat.mul_le_mul (Nat.le_mul_of_pos_right k (by omega : 0 < r+1+1))
      (Nat.succ_le_succ hc)).trans h.2
  unfold poolSize
  exact (Nat.mul_le_mul_left k (show count (size (spread d l t) t) t*m+1 ≤
    (count (size (spread d l t) t) t+1)*m by rw [Nat.succ_mul];omega)).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hu)

end QGCT.Quantum.Residual.Tower
