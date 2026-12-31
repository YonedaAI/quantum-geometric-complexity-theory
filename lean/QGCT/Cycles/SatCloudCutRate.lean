module

public import QGCT.Cycles.SatCloudFactor

/-!
# The sharp exponential rank rate at every large raw cut

For u equal to the shorter side, both Boolean truth matrices for the
raw SAT table have binary log rank asymptotic to u/8, over every
field. Every label with small clouds incurs the same lower bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

variable (K : Type*) [Field K]

def depth (n k : ℕ) := min k (n-k)

def low (r : ℕ) := pinCost r + 8*r.size + 655

def fees (q : ℕ) :=
  (q+4)*11 + 8*Summary.threshold q + 8*q*(q+2) +
    8*q*(1+2^(2^Summary.threshold q)+12)

theorem bound_le (q n : ℕ) : 8*q*Summary.bound q n ≤ (q+4)*n + fees q := by
  unfold Summary.bound Summary.count Summary.width fees
  have hh := Nat.mul_div_le
    ((q+4)*(n+11)+8*Summary.threshold q+8*q*(q+2)) (8*q)
  nlinarith only [hh]

theorem upper_rate {v : ℕ} (hn : fees (8*q) ≤ 4*v) :
    8*q*Summary.bound (8*q) v ≤ (q+1)*v := by
  have hh := bound_le (8*q) v
  nlinarith only [hh,hn]

def width (K : Type*) [Field K] (L : Set Word) (n k : ℕ) (yes : Bool) :=
  if yes then (accept K L n k).rank else (reject K L n k).rank

theorem upper (yes : Bool) (hq : 1 ≤ q) (hn : fees (8*q) ≤ 4*depth n k) :
    8*q*Nat.log 2 (width K sat.language n k yes) ≤ (q+1)*depth n k := by
  have hb : width K sat.language n k yes ≤ 2^Summary.bound (8*q) (depth n k) := by
    cases yes
    · exact Summary.reject_bound K (by omega) _ _
    exact Summary.accept_bound K (by omega) _ _
  have he := Nat.log_monotone (b := 2) hb
  rw [Nat.log_pow (by decide)] at he
  exact (Nat.mul_le_mul_left _ he).trans (upper_rate hn)

theorem lower_exp (yes : Bool) (hf : Cap f n M) (hs : M < 2^r)
    (hn : low r ≤ depth n k) :
    (depth n k - (pinCost r+639))/8 - 1 ≤
      Nat.log 2 (width K (oriented f n) n k yes) := by
  let d := (depth n k - (pinCost r+639))/8
  have hd : r.size < d := by unfold d;unfold low at hn;omega
  have hk : r*(8*r.size+19)+8*d+639 ≤ k := by
    unfold d depth
    unfold low depth pinCost at *
    omega
  have hm : 8*d+639 ≤ n-k := by
    unfold d depth
    unfold low depth at hn
    omega
  apply Nat.le_log_of_pow_le (by decide)
  have hr : r < 2^r.size := Nat.size_le.mp le_rfl
  change 2^(d-1) ≤ _
  cases yes
  · exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le d 1)).trans
      (cap_rank K hf hs hr hd hk hm)
  have he := both_ranks K hf hs hr hd hk hm
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [hu,pow_succ] at he
  rw [hu,Nat.succ_sub_one]
  change 2^u ≤ (accept K (oriented f n) n k).rank
  omega

theorem lower (yes : Bool) (hf : Cap f n M) (hs : M < 2^r)
    (hn : (q+1)*low r ≤ depth n k) :
    q*depth n k ≤ 8*(q+1)*Nat.log 2 (width K (oriented f n) n k yes) := by
  have ht : low r ≤ depth n k := by rw [add_mul,one_mul] at hn;omega
  have he := lower_exp K yes hf hs ht
  have hh : depth n k ≤ 8*Nat.log 2 (width K (oriented f n) n k yes) + low r := by
    unfold low
    omega
  nlinarith only [Nat.mul_le_mul_left (q+1) hh,hn]

def answer (x : Word) := decide (x ∈ sat.language)

theorem cap_answer (n : ℕ) : Cap answer n 0 := by
  intro t C
  by_contra! he
  have hh := C.same ⟨0,he⟩
  rw [answer,answer,decide_eq_true (C.light _),decide_eq_false C.dark] at hh
  contradiction

theorem answer_eq (hn : 1 ≤ n) : oriented answer n = sat.language := by
  ext x
  change decide (x ∈ sat.language) ≠ decide (blank n ∈ sat.language) ↔ _
  rw [decide_eq_false (blank_no hn)]
  simp
  exact Iff.rfl

theorem sharp (yes : Bool) (hq : 1 ≤ q) (h₁ : (q+1)*655 ≤ depth n k)
    (h₂ : fees (8*q) ≤ 4*depth n k) :
    q*depth n k ≤ 8*(q+1)*Nat.log 2 (width K sat.language n k yes) ∧
    8*q*Nat.log 2 (width K sat.language n k yes) ≤ (q+1)*depth n k := by
  have ht : (q+1)*low 0 ≤ depth n k := by simpa [low,pinCost] using h₁
  have he := lower K yes (cap_answer n) (by decide : 0 < (2:ℕ)^0) ht
  rw [answer_eq (by unfold depth at h₁;omega)] at he
  exact ⟨he,upper K yes hq h₂⟩


end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
