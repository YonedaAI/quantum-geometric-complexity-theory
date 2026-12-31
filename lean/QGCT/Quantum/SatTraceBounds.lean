module

public import QGCT.Quantum.SatTraceContext

/-!
# Exponential tradeoff with a linear number of free adaptive signs
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

lemma small_card (A : Type) [Fintype A] {L : ℕ}
    (hL : 1 ≤ L) (h : Fintype.card A ≤ L*m) :
    (small A m).card ≤ (3*L)^m := by
  let x := (1:ℝ)/L
  have hl : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hp : 0 < x := by unfold x; positivity
  have hx : x ≤ 1 := (div_le_one (by linarith : (0:ℝ) < L)).mpr hl
  have hs : (small A m).card * x^m ≤ (x+1)^Fintype.card A := by
    calc
      _ = ∑ _ ∈ small A m, x^m := by simp
      _ ≤ ∑ U ∈ small A m, x^U.card := sum_le_sum fun _ hU =>
        pow_le_pow_of_le_one hp.le hx ((mem_small _).mp hU)
      _ ≤ ∑ U ∈ (univ : Finset A).powerset, x^U.card := by
        exact sum_le_sum_of_subset_of_nonneg
          (fun _ _ => mem_powerset.mpr (subset_univ _)) (fun _ _ _ => by positivity)
      _ = _ := by
        simpa using (Finset.prod_add_one (f:=fun _ : A => x) (univ : Finset A)).symm
  have hh : (x+1)^Fintype.card A ≤ (3:ℝ)^m := by
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp x) _).trans ?_
    rw [← Real.exp_natCast_mul]
    have hx' : (Fintype.card A:ℝ) * x ≤ m*1 := by
      have hb : (Fintype.card A:ℝ) ≤ L*m := by exact_mod_cast h
      calc
        _ ≤ L*m*x := mul_le_mul_of_nonneg_right hb hp.le
        _ = _ := by unfold x;field_simp
    refine (Real.exp_le_exp.mpr hx').trans ?_
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by positivity) Real.exp_one_lt_three.le _
  have hu : ((small A m).card:ℝ) ≤ (3*(L:ℝ))^m := by
    apply le_of_mul_le_mul_right _ (pow_pos hp m)
    rw [← mul_pow,show 3*(L:ℝ)*x = 3 by unfold x;field_simp]
    exact hs.trans hh
  exact_mod_cast hu

lemma small_zero (A : Type) [Fintype A] : (small A 0).card = 1 := by
  have h : small A 0 = {∅} := by ext; simp
  rw [h,card_singleton]

/-- Parameters used for a linear allowance of adaptively chosen signs. -/
def Good (m : ℕ) {k : ℕ} (p : Program signature (288*m) k) :=
  k ≤ rate*(288*m) ∧ Overlap p

theorem exists_good (hm : 0 < m) :
    ∃ k, ∃ p : Program signature (288*m) k, Good m p := by
  have : NeZero (288*m) := ⟨by omega⟩
  obtain ⟨k,p,_,hk,hp⟩ := extension (Program.empty : Program signature (288*m) 0)
  exact ⟨k,p,by simpa using hk,hp⟩

variable {q : Program signature (288*m) k}

lemma Good.wires (h : Good m q) : 288*m+k ≤ 2^41*m := by
  have hk := h.1
  unfold rate at hk
  omega

theorem Good.length (h : Good m q) :
    288*m ≤ width q ∧ width q ≤ (4*(2^41*m)) * (24*(2^41*m).size+31) := by
  have he := h.wires
  exact ⟨(Nat.le_add_right _ _).trans (width_lower q),(width_upper q).trans
    (Nat.mul_le_mul (by omega) (by have := Nat.size_le_size he;omega))⟩

theorem Good.patches (h : Good m q) :
    (small (Wire (288*m) k) m).card ≤ 2^(43*m) := by
  have hc : Fintype.card (Wire (288*m) k) ≤ 2^41*m := by rw [wire_card];exact h.wires
  rw [pow_mul]
  exact (small_card _ (by decide) hc).trans (Nat.pow_le_pow_left (by decide) m)

theorem Good.context (h : Good m q) (J : Finset I)
    (cut : I → Block (288*m) k) (g : I → Signs (288*m) k → Bool)
    (hl : ∀ i, Local (cut i) (g i))
    (hc : ∀ x, ∃ i ∈ J, Balanced (96*m) (cut i) ∧ Context q (cut i) (g i) m x) :
    2^(53*m) ≤ 2 * J.card := by
  have h₀ := context_cover h.2 (by omega) J cut g hl hc
  apply le_of_mul_le_mul_right _ (show 0 < 2^(43*m) by positivity)
  rw [← pow_add,show 53*m+43*m = 96*m by omega,Nat.mul_comm 2 J.card,Nat.mul_assoc]
  exact h₀.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h.patches))

end QGCT.Quantum.SatTrace
