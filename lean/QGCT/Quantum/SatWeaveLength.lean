module

public import QGCT.Quantum.SatWeaveScale

/-!
# Linear binary length despite variable names and delimiters
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

open Cslib.Encoding Cslib.Complexity Turing.MultiTapeTM

namespace Efficient

variable {S : Schema} (h : Efficient S)
include h

lemma cube_cost (hk : k ≤ S.b-S.b/2) (hu : m ≤ S.b) (hv : n ≤ S.b) :
    S.b*(2^k*m*n) ≤ 2^S.b := by
  calc
    _ ≤ S.b*(2^k*S.b*S.b) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hu) hv)
    _ = S.b^3 * 2^k := by ring
    _ ≤ _ := half_saving h.large hk

lemma code_width :
    32*2^S.c + (S.b*(S.p+1) + (2^S.a+2^S.z)) ≤ 2^(S.b+7) := by
  have ht := h.thin
  have hl := h.large
  have hu := h.step_budget
  have hk : S.b*S.p ≤ S.b*(S.b*S.p) := Nat.le_mul_of_pos_left _ (by omega)
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (show S.c ≤ S.b by omega)
  have ha := Nat.pow_le_pow_right (by decide : 0 < 2) (show S.a ≤ S.b by have := h.left;omega)
  have hz := Nat.pow_le_pow_right (by decide : 0 < 2) (show S.z ≤ S.b by have := h.right;omega)
  have hb := Nat.lt_two_pow_self (n:=S.b)
  rw [pow_add,Nat.mul_add,Nat.mul_one]
  norm_num
  omega

lemma demand_cost : S.b*(4*(2^S.a*2^S.z)) ≤ 64*2^S.b := by
  calc
    _ ≤ 16*S.c * (4*(2^S.a*2^S.z)) := Nat.mul_le_mul_right _ h.dense
    _ = 64 * (2^S.d * (2^S.a*2^S.z)) := by rw [h.word];ring
    _ = _ := by rw [← pow_add,← pow_add,← h.split]

lemma mass_bound : S.b*S.budget ≤ 600 * 2^S.b := by
  have hl := h.large
  have ht := h.thin
  have he := h.split
  have hv := Nat.lt_two_pow_self (n:=S.d)
  rw [← h.word] at hv
  have hc : S.c ≤ S.b-S.b/2 := by omega
  have h₀ : S.b*(2^S.c*2) ≤ 2^S.b := by
    simpa using h.cube_cost hc (show 2 ≤ S.b by omega) (show 1 ≤ S.b by omega)
  have h₁ : S.b*(S.b*2) ≤ 2*2^S.b := by
    rw [← Nat.mul_assoc,← sq,Nat.mul_comm];exact Nat.mul_le_mul_left _ h.b_square
  have h₂ : S.b*(2^S.a*(S.a+2)) ≤ 2^S.b := by
    simpa using h.cube_cost h.left
      (show S.a+2 ≤ S.b by have := h.left;omega) (show 1 ≤ S.b by omega)
  have h₃ : S.b*(2^S.z*(S.z+2)) ≤ 2^S.b := by
    simpa using h.cube_cost h.right
      (show S.z+2 ≤ S.b by have := h.right;omega) (show 1 ≤ S.b by omega)
  have h₄ := h.cube_cost hc (show 2^S.d ≤ S.b by rw [← h.word];omega)
    (show S.d+2 ≤ S.b by omega)
  have h₅ : S.b*(16*S.b*S.p) ≤ 512*2^S.b := by
    rw [show S.b*(16*S.b*S.p) = 16*(S.b*(S.b*S.p)) by ring]
    have := h.step_budget
    omega
  have h₆ := h.demand_cost
  rw [Schema.budget,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  omega

theorem length_le (x : BitString (S.length m)) :
    (encCNF (S.formula x)).length ≤ 6000 * 2^S.b := by
  have hl := h.large
  have hu := S.size_bound h.code_width x
  calc
    _ ≤ (8*(S.b+7)+10)*S.budget := hu
    _ ≤ 10*S.b*S.budget := Nat.mul_le_mul_right _ (by omega)
    _ = 10*(S.b*S.budget) := by ring
    _ ≤ _ := by have := h.mass_bound;omega

end Efficient

theorem project_at (hb : 64 ≤ b) (hL : 6000*2^b+740 ≤ L) :
    ∃ e : BitString (2^b + b*(2^b/b)) → BitString L, Projection e ∧
      ∀ x, Prefix.sat.language.slice L (e x) = andreev b (2^b/b) x := by
  obtain ⟨S,rfl,h⟩ := choose_schema hb
  exact S.project h.block_fit ((Nat.add_le_add_right (h.length_le _) _).trans hL)

end QGCT.Quantum.SatWeave
