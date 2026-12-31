module

public import QGCT.Catalog.SATOpen

/-!
# Sharp finite logarithmic bounds for the unrestricted menu

Use binary length k of the input length m. The gap between the
lower and upper coefficients of m is at most the binary length
of k+3, plus a constant and the initial boundary terms.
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

namespace Census

open Paired

def width (m : ℕ) := m.size - (m.size+3).size - 7
def lower (m : ℕ) := (m-19)*width m

theorem start_le (u : ℕ) : start u ≤ 128*(u+3)*2^u := by
  unfold start exponent bits
  have h : 1 ≤ 2^u := Nat.two_pow_pos _
  nlinarith [Nat.mul_le_mul_left u h]

theorem width_works (hw : 0 < width m) :
    start (width m-1) ≤ m := by
  let u := width m-1
  have hh : u ≤ m.size := by unfold u width; omega
  have ha : u+3 < 2^((m.size+3).size) :=
    (Nat.add_le_add_right hh 3).trans_lt (Nat.size_le.mp le_rfl)
  have hx : 7 + (m.size+3).size + u < m.size := by
    unfold u width at *
    omega
  calc
    _ ≤ 128*(u+3)*2^u := start_le _
    _ ≤ 2^7 * 2^((m.size+3).size) * 2^u :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha.le)
    _ = 2^(7 + (m.size+3).size + u) := by rw [pow_add,pow_add]
    _ ≤ _ := Nat.lt_size.mp hx

theorem hard_at_length (hm : 203 ≤ m) :
    ∃ x : List Bool, x.length = m ∧ x ∉ sat.language ∧
      ∀ L, Positive L m → x ∉ L → lower m ≤ price L m := by
  by_cases hw : 0 < width m
  · obtain ⟨x,hx,hn,hh⟩ := everywhere (width_works hw)
    unfold lower
    rw [← Nat.sub_add_cancel hw]
    exact ⟨x,hx,hn,hh⟩
  obtain ⟨x,hx,hn⟩ := negative hm
  exact ⟨x,hx,hn,fun _ _ _ => by simp [lower,Nat.eq_zero_of_not_pos hw]⟩

theorem lower_cost (m : ℕ) : lower m ≤ cost m := by
  by_cases hw : 0 < width m
  · have hh := above (width_works hw)
    rwa [threshold,Nat.sub_add_cancel hw] at hh
  simp [lower,Nat.eq_zero_of_not_pos hw]

theorem upper_cost (m : ℕ) : cost m ≤ (m+1)*(m.size+3) := by
  refine (below m).trans ?_
  rw [upper,Nat.mul_comm]
  apply Nat.mul_le_mul_left
  rw [Nat.size_le,pow_add]
  have hh : m < 2^m.size := Nat.size_le.mp le_rfl
  omega

theorem window (m : ℕ) :
    (m-19)*(m.size - (m.size+3).size - 7) ≤ cost m ∧
      cost m ≤ (m+1)*(m.size+3) :=
  ⟨lower_cost m,upper_cost m⟩

theorem real_catalog (hm : 203 ≤ m) :
    (∃ c, Covers c m ((m+1)*(m.size+3))) ∧
      (∀ c b, Covers c m b → (m-19)*(m.size - (m.size+3).size - 7) ≤ b) :=
  ⟨(open_iff hm).mp (upper_cost m),
    fun c _ h => (lower_cost m).trans ((open_iff hm).mpr ⟨c,h⟩)⟩

end Census

end QGCT.Catalog.Split
