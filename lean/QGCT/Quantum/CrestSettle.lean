module

public import QGCT.Quantum.CrestCharge
public import QGCT.Quantum.CrestShape
public import QGCT.Quantum.BranchSettle

/-!
# Restoring the nineteen-fifths price
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Crest

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l P : ℕ} {S : Finset (Fin (m*m))} {H : Finset (Fin m)} {r : ℕ}

open scoped Classical

def bound (k r A H G m : ℕ) :=
  19*k*r*A ≤ 5*k*r*H + 48000000000*k*H + r*(500000000*G+57000000000*(m*m))

theorem settle {a b c u v w G k r t m S T N : ℕ}
    (hprice : v+4*a ≤ u+4*b) (hv : v ≤ u) (hw : w ≤ v)
    (hshape : 19*k*b ≤ 5*k*v + 500000000*k*(S+T) + 500000000*G + 50000000*k*m)
    (hcharge : w+4*b ≤ v+4*c+12*t*m+8*N) (hissue : 96*w+S+T ≤ 96*v+16*t*m+96*N)
    (h₁ : k*m ≤ m*m) (h₂ : k*(r+1)*t*m ≤ m*m) (h₃ : k*(r+1)*N ≤ m*m)
    (ih : bound k r c w G m) : bound k (r+1) a u G m := by
  have ha : 19*a+5*v ≤ 5*u+19*b := by omega
  have hb : 19*b+5*w ≤ 5*v+19*c+60*t*m+40*N := by
    linarith only [hcharge,hw,Nat.zero_le (t*m),Nat.zero_le N]
  unfold bound at *
  linarith only [Nat.mul_le_mul_left (k*(r+1)) ha,
    Nat.mul_le_mul_left (48000000000*k) hv,Nat.mul_le_mul_left (k*r) hb,
    hshape,Nat.mul_le_mul_left (500000000*k) hissue,h₁,h₂,h₃,ih,
    Nat.zero_le (k*r*t*m),Nat.zero_le (k*r*N),Nat.zero_le (m*m)]

def cap (k P : ℕ) := 32*(8*branchBound k P)+14

def floorSize (k l K d : ℕ) :=
  let t := Spire.quota (k*K) K
  let s := size (spread d l t) t
  K + room (request k K) + s + d + t + count s t + 1

def radius : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, _, 0, _ => 0
  | k, l, r+1, P =>
    let K := cap k P
    floorSize k l K (radius k l r (budget (k*K) K (Spire.quota (k*K) K)))

end QGCT.Quantum.Residual.Crest
