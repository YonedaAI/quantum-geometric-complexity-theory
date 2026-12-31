module

public import QGCT.Quantum.ContourCharge
public import QGCT.Quantum.ContourShape
public import QGCT.Quantum.CrestSettle

/-!
# Restoring the weighted component bound
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Contour

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l P : ℕ} {S : Finset (Fin (m*m))} {H : Finset (Fin m)} {r : ℕ}

open scoped Classical

def bound (k r A H G m : ℕ) :=
  80*k*r*A ≤ 21*k*r*H + 965000000000*k*H + r*(5000000000*G+2896000000000*(m*m))

theorem settle {a b c u v w G k r t m S T N : ℕ}
    (hprice : v+4*a ≤ u+4*b) (hv : v ≤ u) (hw : w ≤ v)
    (hshape : 80*k*b ≤ 21*k*v + 5000000000*k*(S+T) + 5000000000*G + 500000000*k*m)
    (hcharge : w+4*b ≤ v+4*c+12*t*m+8*N) (hissue : 193*w+S+T ≤ 193*v+386*t*m+193*N)
    (h₁ : k*m ≤ m*m) (h₂ : k*(r+1)*t*m ≤ m*m) (h₃ : k*(r+1)*N ≤ m*m)
    (ih : bound k r c w G m) : bound k (r+1) a u G m := by
  have ha : 80*a+21*v ≤ 21*u+80*b := by omega
  have hb : 80*b+21*w ≤ 21*v+80*c+252*t*m+168*N := by
    linarith only [hcharge,hw,Nat.zero_le (t*m),Nat.zero_le N]
  unfold bound at *
  linarith only [Nat.mul_le_mul_left (k*(r+1)) ha,
    Nat.mul_le_mul_left (965000000000*k) hv,Nat.mul_le_mul_left (k*r) hb,
    hshape,Nat.mul_le_mul_left (5000000000*k) hissue,h₁,h₂,h₃,ih,
    Nat.zero_le (k*r*t*m),Nat.zero_le (k*r*N),Nat.zero_le (m*m)]

end QGCT.Quantum.Residual.Contour
