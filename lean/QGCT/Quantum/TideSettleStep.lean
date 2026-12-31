module

public import QGCT.Quantum.TideCharge
public import QGCT.Quantum.TideShape
public import QGCT.Quantum.CrestSettle

/-!
# Restoring the bound after paired control assignments
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tide

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l P : ℕ} {S : Finset (Fin (m*m))} {H : Finset (Fin m)} {r : ℕ}

open scoped Classical

def bound (k r A H G m : ℕ) :=
  23*k*r*A ≤ 6*k*r*H + 485000000000*k*H + r*(5000000000*G+1456000000000*(m*m))

theorem settle {a b c u v w G k r t m S T N : ℕ}
    (hprice : v+4*a ≤ u+4*b) (hv : v ≤ u) (hw : w ≤ v)
    (hshape : 23*k*b ≤ 6*k*v + 5000000000*k*(S+T) + 5000000000*G + 500000000*k*m)
    (hcharge : w+4*b ≤ v+4*c+12*t*m+8*N) (hissue : 97*w+S+T ≤ 97*v+194*t*m+97*N)
    (h₁ : k*m ≤ m*m) (h₂ : k*(r+1)*t*m ≤ m*m) (h₃ : k*(r+1)*N ≤ m*m)
    (ih : bound k r c w G m) : bound k (r+1) a u G m := by
  have ha : 23*a+6*v ≤ 6*u+23*b := by omega
  have hb : 23*b+6*w ≤ 6*v+23*c+72*t*m+48*N := by
    linarith only [hcharge,hw,Nat.zero_le (t*m),Nat.zero_le N]
  unfold bound at *
  linarith only [Nat.mul_le_mul_left (k*(r+1)) ha,
    Nat.mul_le_mul_left (485000000000*k) hv,Nat.mul_le_mul_left (k*r) hb,
    hshape,Nat.mul_le_mul_left (5000000000*k) hissue,h₁,h₂,h₃,ih,
    Nat.zero_le (k*r*t*m),Nat.zero_le (k*r*N),Nat.zero_le (m*m)]

def floorSize (k l K d : ℕ) :=
  let t := quota (k*K) K
  let s := size (spread d l t) t
  K + room (request k K) + s + d + t + count s t + count (2*(s+t)) t + 1

def radius : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, _, 0, _ => 0
  | k, l, r+1, P =>
    let K := Crest.cap k P
    floorSize k l K (radius k l r (budget (k*K) K (quota (k*K) K)))

lemma bills {J : ℕ} (h : enough m k (r+1) J) (hm : 1 ≤ m)
    (hc : count (size (spread d l t) t) t + count (2*(size (spread d l t) t+t)) t + 1 ≤ J) :
    k*(r+1)*reserveSize d l t m ≤ m*m := by
  have h' := h.bill hc
  rw [mul_assoc (k*(r+1))] at h'
  refine (Nat.mul_le_mul_left _ ?_).trans h'
  unfold reserveSize poolSize
  rw [Nat.succ_mul _ m,add_mul _ _ m]
  omega

end QGCT.Quantum.Residual.Tide
