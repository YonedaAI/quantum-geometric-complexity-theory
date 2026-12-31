module

public import QGCT.Catalog.SATPathPositive

/-!
# A direct nondeterministic lower bound for the fixed SAT language

The proof handles arbitrary branching without charging a certificate
or randomness. On positive instances only one accepting trajectory
must have the stated time and space bounds.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

open Parity

variable {q : ℕ}

open Filter Asymptotics

variable {t s : ℕ → ℕ}

def positive (H : Supports N sat.language m T S) (he : Parity.length d p q = m) :
    Positive N d p q T S where
  runs z := ((H _ ((word_length z.val.1 z.val.2).trans he)).1
    ((word_sat p q z.val.1 z.val.2).mpr z.property)).record
  sound z h := (word_sat p q z.1 z.2).mp
    ((H _ ((word_length z.1 z.2).trans he)).2 h)

theorem direct [Finite Q] (H : Supports N sat.language m T S) (hm : 86016 ≤ m) :
    m^2 ≤ 2048*(m.size+4)*(costBits k Q T S*T) := by
  have hv := Coins.threshold hm
  obtain ⟨p,q,he,hg⟩ := Parity.every_length hv
  have hd : 8 ≤ Parity.size m := (size_bounds hv).1
  have hh := (positive H he).product (by omega)
  have hu := (size_bounds hv).2.2
  have hx := Nat.mul_le_mul hu.le hg
  rw [pow_two]
  calc
    _ ≤ (2*Parity.size m*factor m)*(2*gapLength p q) := hx
    _ = 4*factor m*(gapLength p q*Parity.size m) := by ring
    _ ≤ 4*factor m*(costBits k Q T S*T) := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (by omega : Parity.size m ≤ 2*Parity.size m-3)).trans hh)
    _ = _ := by unfold factor; ring

theorem nondeterministic [Finite Q] (H : N.DecidesInTimeAndSpace encBits sat.language
    (fun x => t x.length) (fun x => s x.length)) (hm : 86016 ≤ m) :
    m^2 ≤ 2048*(m.size+4)*(costBits k Q (t m) (s m)*t m) :=
  direct (support H m) hm

theorem sat_required (H : (sat.language : Set (List Bool)) ∈ NTISP encBits t s) :
    ∃ C : ℕ, ∀ m : ℕ, 86016 ≤ m → m^2 ≤ C*Coins.weight t s m := by
  obtain ⟨k,Q,hQ,N,a,b,h⟩ := mem_NTISP_iff.mp H
  obtain ⟨C,hC⟩ := absorb k Q a b
  refine ⟨2048*C,fun m hm => ?_⟩
  have hu := nondeterministic (t := fun m => a*t m+b) (s := fun m => a*s m+b) h hm
  exact hu.trans ((Nat.mul_le_mul_left (2048*(m.size+4)) (hC (t m) (s m))).trans_eq
    (by unfold Coins.weight; ring))

theorem sat_littleO (h : (fun m => (Coins.weight t s m : ℝ)) =o[atTop] (fun m => (m:ℝ)^2)) :
    (sat.language : Set (List Bool)) ∉ NTISP encBits t s :=
  fun H => excluded h (sat_required H)


end Paths

end QGCT.Catalog.Split
