module

public import QGCT.Quantum.BranchCharge
public import QGCT.Quantum.TowerSettle

/-!
# Balancing simultaneous edit costs and transmissions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Branch

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l P : ℕ} {C : Circuit signature (m*m) 1} {S : Finset (Fin (m*m))}
    {h : Fin C.size} {H : Finset (Fin m)} {r J : ℕ}

open scoped Classical

def bound (k r A H G m : ℕ) :=
  11*k*r*A ≤ 3*k*r*H + 520000*k*H + r*(150000*G+803000*(m*m))

theorem settle {a b c u v w G k r t m S N : ℕ}
    (hprice : v+4*a ≤ u+4*b) (hv : v ≤ u) (hw : w ≤ v)
    (hshape : 11*k*b ≤ 3*k*v + 65000*k*S + 150000*G + 22000*k)
    (hcharge : w+4*b ≤ v+4*c+10*t*m+4*N) (hissue : 8*w+S ≤ 8*v+4*t*m+8*N)
    (h₁ : k ≤ m*m) (h₂ : k*(r+1)*t*m ≤ m*m) (h₃ : k*(r+1)*N ≤ m*m)
    (ih : bound k r c w G m) : bound k (r+1) a u G m := by
  have ha : 11*a+3*v ≤ 3*u+11*b := by omega
  have hb : 11*b+3*w ≤ 3*v+11*c+30*t*m+12*N := by
    linarith only [hcharge,hw,Nat.zero_le (t*m),Nat.zero_le N]
  unfold bound at *
  linarith only [Nat.mul_le_mul_left (k*(r+1)) ha,
    Nat.mul_le_mul_left (520000*k) hv,Nat.mul_le_mul_left (k*r) hb,
    hshape,Nat.mul_le_mul_left (65000*k) hissue,h₁,h₂,h₃,ih,
    Nat.zero_le (k*r*t*m),Nat.zero_le (k*r*N),Nat.zero_le (m*m)]

def cap (k P : ℕ) := 12*(2*branchBound k P+1)+2

def radius : ℕ → ℕ → ℕ → ℕ → ℕ
  | _, _, 0, _ => 0
  | k, l, r+1, P =>
    let K := cap k P
    floorSize k l K (radius k l r (budget (k*K) K (quota k K)))

lemma bills (h : enough m k (r+1) J) (hm : 1 ≤ m)
    (hc : count (size (spread d l t) t) t ≤ J) :
    k*(r+1)*poolSize d l t m ≤ m*m := by
  have hu : k*(r+1)*(count (size (spread d l t) t) t+1) ≤ m :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left k (Nat.le_succ _))
      (Nat.succ_le_succ hc)).trans h.2
  unfold poolSize
  exact (Nat.mul_le_mul_left (k*(r+1)) (show count (size (spread d l t) t) t*m+1 ≤
    (count (size (spread d l t) t) t+1)*m by rw [Nat.succ_mul];omega)).trans (by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hu)

end QGCT.Quantum.Residual.Branch
