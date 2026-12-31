module

public import QGCT.Gap.TupleWide
public import Cslib.Foundations.Data.Nat.Asymptotics

/-!
# Simultaneous cost when there are many outputs

With 2^d output labels and n ≤ d, allocate b ≈ d bits per
piece in the common library. At fixed c, the relative error
1/c holds uniformly in n as soon as d is large enough.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {s c : ℕ}

theorem estimate_library (hn : n ≤ d) (hd : 0 < d)
    (h : b + s = d) (hb : 0 < b) (hs : 20*c*d^3 ≤ 2^s) :
    2*c*d*((2^n / b + 1)*2^b*(b*(2*n+2)+1)) ≤ 2^(n+d) := by
  have h₁ : 2^n/b + 1 ≤ 2 * 2^n := by
    have := Nat.div_le_self (2^n) b
    have : 0 < 2^n := by positivity
    omega
  have h₂ : b*(2*n+2)+1 ≤ 5*d^2 := by
    have h₃ : b*(2*n+2) ≤ d*(4*d) := by gcongr <;> omega
    nlinarith
  calc
    _ ≤ 2*c*d*((2*2^n)*2^b*(5*d^2)) := by gcongr
    _ = 20*c*d^3*2^b*2^n := by ring
    _ ≤ 2^s*2^b*2^n := by gcongr
    _ = 2^(n+d) := by rw [← pow_add,← pow_add,show s+b+n = n+d by omega]

theorem estimate_program (h : (2*c+1)*s ≤ d) (he : b+s = d) :
    2*c*d*(2^d*(2^n / b)) ≤ (2*c+1)*2^(n+d) := by
  have hd : 2*c*d ≤ (2*c+1)*b := by nlinarith
  calc
    _ ≤ (2*c+1)*b*(2^d*(2^n / b)) := by gcongr
    _ = (2*c+1)*2^d*(b*(2^n / b)) := by ring
    _ ≤ (2*c+1)*2^d*2^n := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
    _ = _ := by rw [mul_assoc,← pow_add,add_comm d]

theorem estimate_wide (v : Table n d) (hn : n ≤ d) (hd : 0 < d)
    (h : (2*c+1)*s ≤ d) (hs : 20*c*d^3 ≤ 2^s) (h' : s < d) :
    c*d*poolCost (Set.range v) ≤ (c+1)*2^(n+d) := by
  have hb : 0 < d-s := by omega
  have he : d-s+s = d := by omega
  have hu := Nat.mul_le_mul_left (2*c*d) (wide v hb)
  rw [mul_add] at hu
  have hm := hu.trans (Nat.add_le_add (estimate_library hn hd he hb hs)
    (estimate_program (n:=n) h he))
  linarith only [hm]

theorem wide_limit (c : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ n ≤ d, ∀ v : Table n d,
      c*d*poolCost (Set.range v) ≤ (c+1)*2^(n+d) := by
  let k := 2*c+2
  have hk : 2 ≤ k := by unfold k; omega
  obtain ⟨s₀,hs₀⟩ := Filter.eventually_atTop.mp
    (Nat.eventually_mul_pow_le_pow (20*c*(2*k)^3) 3 (show 1 < 2 by decide))
  refine ⟨k*(s₀+1),fun d hd n hn v => ?_⟩
  let s := d/k
  have hs : s₀ + 1 ≤ s := (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr
    (by rw [mul_comm]; exact hd)
  have hx : k*s ≤ d := Nat.mul_div_le _ _
  have ht : d < k*(s+1) := Nat.lt_mul_div_succ _ (by omega)
  have hz : (2*c+1)*s ≤ d := (Nat.mul_le_mul_right _ (show 2*c+1 ≤ k by
    unfold k; omega)).trans hx
  apply estimate_wide v hn (by nlinarith) hz _ (by nlinarith)
  calc
    _ ≤ 20*c*(2*k*s)^3 := by gcongr; nlinarith
    _ = 20*c*(2*k)^3*s^3 := by ring
    _ ≤ 2^s := hs₀ s (by omega)

end QGCT.Gap.Tuple
