module

public import QGCT.Quantum.RidgeCharge
public import QGCT.Quantum.CliffShape
public import QGCT.Quantum.CrestSettle

/-!
# Restoring the weighted component bound
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Cliff

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l P : ℕ} {S : Finset (Fin (m*m))} {H : Finset (Fin m)} {r : ℕ}

open scoped Classical

def bound (k r A H G m : ℕ) :=
  118*k*r*A ≤ 31*k*r*H + 960000000000*k*H + r*(5000000000*G+1122000000000*(m*m))

theorem settle {a b c u v w G k r t m S T N : ℕ}
    (hprice : v+4*a ≤ u+4*b) (hv : v ≤ u) (hw : w ≤ v)
    (hshape : 118*k*b ≤ 31*k*v + 5000000000*k*(S+T) + 5000000000*G + 500000000*k*m)
    (hcharge : w+4*b ≤ v+4*c+12*t*m+8*N) (hissue : 192*w+S+T ≤ 192*v+32*t*m+192*N)
    (h₁ : k*m ≤ m*m) (h₂ : k*(r+1)*t*m ≤ m*m) (h₃ : k*(r+1)*N ≤ m*m)
    (ih : bound k r c w G m) : bound k (r+1) a u G m := by
  have ha : 118*a+31*v ≤ 31*u+118*b := by omega
  have hb : 118*b+31*w ≤ 31*v+118*c+372*t*m+248*N := by
    linarith only [hcharge,hw,Nat.zero_le (t*m),Nat.zero_le N]
  unfold bound at *
  linarith only [Nat.mul_le_mul_left (k*(r+1)) ha,
    Nat.mul_le_mul_left (960000000000*k) hv,Nat.mul_le_mul_left (k*r) hb,
    hshape,Nat.mul_le_mul_left (5000000000*k) hissue,h₁,h₂,h₃,ih,
    Nat.zero_le (k*r*t*m),Nat.zero_le (k*r*N),Nat.zero_le (m*m)]

end QGCT.Quantum.Residual.Cliff
