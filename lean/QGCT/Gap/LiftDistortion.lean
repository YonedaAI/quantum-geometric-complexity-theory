module

public import QGCT.Gap.LiftTransfer
public import QGCT.Batch.Polynomial

/-!
# Polynomial distortion can be tested inside a single class

It suffices to test the unrestricted simulation inequality on essential
functions with any one prescribed two-row equivalence class. A more
general statement permits the class to vary with the payload length
as long as a polynomial-size representative is available.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Lift

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube

variable {n k d : ℕ} {f : BooleanFunction (n+1)} {g : BooleanFunction k}

theorem pull_factor (hf : UsesEveryBit f) (hg : HasFactor {transfer f g} d) :
    HasFactor {g} (d*(poolCost {f}+41*k+101)+(10*k+15)) := by
  rw [hasFactor_iff_runs]
  intro N c hc
  by_cases hi : ({g} : Pool k) ⊆ inputs k
  · have hu := cost_mono hi
    rw [cost_free] at hu
    rw [Nat.eq_zero_of_le_zero hu,mul_zero]
    exact Nat.zero_le _
  have hn : N ≤ c := by
    have hu := price_le_batch (unitPrice k) Nat.one_pos {g} N
    simp only [unitPrice,hi,ite_false,mul_one] at hu
    exact hu.trans (batchCost_le hc)
  have h₁ := transfer_lower hf g 1
  simp only [batchCost_one,one_mul] at h₁
  have h₂ := transfer_upper f g N
  have h₃ := batchCost_upper {f} N
  have h₄ := hg.bound N
  have h₅ := batchCost_le hc
  linarith only [Nat.mul_le_mul_left N h₁,Nat.mul_le_mul_left d h₂,
    Nat.mul_le_mul_left d h₃,h₄,Nat.mul_le_mul_left d h₅,
    Nat.mul_le_mul_right (d*(poolCost {f}+41*k+100)+(10*k+15)) hn]

def Test (P : ∀ m, BooleanFunction m → Prop) : Prop :=
  ∃ e m : ℕ, ∀ j ≥ m, ∀ h : BooleanFunction j, P j h → HasFactor {h} (j^e)

/-- Each chosen class contains all payloads of length k. -/
def Representatives (P : ∀ m, BooleanFunction m → Prop) : Prop :=
  ∃ t m : ℕ, ∀ k ≥ m, ∃ (n : ℕ) (f : BooleanFunction (n+1)),
    UsesEveryBit f ∧ width n k ≤ k^t ∧ poolCost {f}+41*k+101 ≤ k^t ∧
      ∀ g : BooleanFunction k, P (width n k) (transfer f g)

theorem factor_bound {n t e : ℕ} (hk : 2 ≤ k) (hn : n ≤ k^t)
    {s : ℕ} (hs : s+41*k+101 ≤ k^t) :
    n^e*(s+41*k+101) + (10*k+15) ≤ k^(t*e+t+1) := by
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_left hn e) hs
  rw [← pow_mul,← pow_add] at h₁
  have h₂ := Nat.pow_le_pow_right (show 0 < k by omega) (show t ≤ t*e+t by omega)
  have h₃ := Nat.mul_le_mul_left (k^(t*e+t)) hk
  rw [pow_succ]
  omega

theorem polynomial_via {P : ∀ m, BooleanFunction m → Prop} (hp : Representatives P) :
    PolynomialDistortion ↔ Test P := by
  rw [polynomial_iff_eventual]
  constructor
  · rintro ⟨e,m,h⟩
    exact ⟨e,m,fun i hi f _ => h i hi f⟩
  rintro ⟨e,m,h⟩
  obtain ⟨t,u,hu⟩ := hp
  refine ⟨t*e+t+1,u+m+2,?_⟩
  intro k hk g
  obtain ⟨n,f,hf,hw,hs,hg⟩ := hu k (by omega)
  have hm : m ≤ width n k := by unfold width; omega
  exact (pull_factor hf (h _ hm _ (hg g))).mono (factor_bound (by omega) hw hs)

def member (f : BooleanFunction (n+1)) (k : ℕ) (g : BooleanFunction k) : Prop :=
  UsesEveryBit g ∧ Nonempty (Mutual f g)

theorem representative (hf : UsesEveryBit f) : Representatives (member f) := by
  refine ⟨2,n+poolCost {f}+150,?_⟩
  intro k hk
  refine ⟨n,f,hf,(width_le n k).trans ?_,?_,fun g =>
    ⟨transfer_essential hf (by omega) g,⟨sameClass f g⟩⟩⟩
  · nlinarith
  nlinarith

/-- The polynomial distortion problem remains equivalent after fixing
an arbitrary essential outer function and its entire two-row class. -/
theorem polynomial_class (hf : UsesEveryBit f) :
    PolynomialDistortion ↔ Test (member f) :=
  polynomial_via (representative hf)


end QGCT.Gap.Slices.Lift
