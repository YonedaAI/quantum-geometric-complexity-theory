module

public import QGCT.Quantum.SpireCharge
public import QGCT.Quantum.BranchSettle

/-!
# Restoring the fifteen-fourths price
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Spire

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l P : ℕ} {S : Finset (Fin (m*m))} {H : Finset (Fin m)} {r : ℕ}

open scoped Classical

def bound (k r A H G m : ℕ) :=
  15*k*r*A ≤ 4*k*r*H + 11520000*k*H + r*(300000*G+13500000*(m*m))

theorem settle {a b c u v w G k r t m S N : ℕ}
    (hprice : v+4*a ≤ u+4*b) (hv : v ≤ u) (hw : w ≤ v)
    (hshape : 15*k*b ≤ 4*k*v + 240000*k*S + 300000*G + 32000*k)
    (hcharge : w+4*b ≤ v+4*c+10*t*m+4*N) (hissue : 48*w+S ≤ 48*v+8*t*m+48*N)
    (h₁ : k ≤ m*m) (h₂ : k*(r+1)*t*m ≤ m*m) (h₃ : k*(r+1)*N ≤ m*m)
    (ih : bound k r c w G m) : bound k (r+1) a u G m := by
  have ha : 15*a+4*v ≤ 4*u+15*b := by omega
  have hb : 15*b+4*w ≤ 4*v+15*c+40*t*m+16*N := by
    linarith only [hcharge,hw,Nat.zero_le (t*m),Nat.zero_le N]
  unfold bound at *
  linarith only [Nat.mul_le_mul_left (k*(r+1)) ha,
    Nat.mul_le_mul_left (11520000*k) hv,Nat.mul_le_mul_left (k*r) hb,
    hshape,Nat.mul_le_mul_left (240000*k) hissue,h₁,h₂,h₃,ih,
    Nat.zero_le (k*r*t*m),Nat.zero_le (k*r*N),Nat.zero_le (m*m)]

def floorSize (k l K d : ℕ) :=
  let t := quota (k*K) K
  let s := size (spread d l t) t
  K + room (request k K) + s + d + t + count s t + 1

def radius : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, _, 0, _ => 0
  | k, l, r+1, P =>
    let K := Branch.cap k P
    floorSize k l K (radius k l r (budget (k*K) K (quota (k*K) K)))

end QGCT.Quantum.Residual.Spire
