module

public import QGCT.Cycles.SatOne
public import QGCT.Catalog.SATFixedGrid

/-!
# A fixed polynomial selector against each fixed clock degree

For any two descriptions separable by a polynomial family of marker
inputs, one description suffices to disagree along every indexed marker.
The degree is fixed before the description is chosen.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Degree

open Cslib.Complexity.UniformDiagonalization
open _root_.Turing Turing.MultiTapeTM.Universal

variable {d m : ℕ} {A B D : Description}

def limited (d i : ℕ) (x : List Bool) : Bool :=
  pIndexedCap ((i,x), (2*x.length+2)^(d+1))

theorem limited_eq (x : List Bool) {i : ℕ} (hi : i ≤ d+1) :
    limited d i x = pIndexed (i,x) :=
  pIndexedCap_eq_pIndexed_of_le (Nat.pow_le_pow_right (by omega) hi)

structure Mark (A B : Description) where
  item : ℕ → List Bool
  polynomial : ComputableInPolyTime item encUnary encBits
  yes : Bool
  length : ∀ n, 4 < n → (item n).length = n
  response : ∀ n, 4 < n → ∀ b, item n ∈ (pick A B b).language ↔ b = yes

def actual : Mark sat rival where
  item := marker
  polynomial := marker_time
  yes := false
  length _ hn := marker_length hn
  response n _ b := by cases b <;> simp [pick,(distinct_mark n).1,(distinct_mark n).2]

def nearby : Mark sat (extra false) where
  item := pin false
  polynomial := pin_time _
  yes := true
  length _ hn := pin_length _ (by omega)
  response n hn b := by
    cases b
    · simp [pick,pin_reject]
    simp [pick,extra_iff,pin_length _ (show 0 < n by omega)]

variable (P : Mark A B)

def choice (d m n : ℕ) : Bool :=
  if decide (n ≤ m) then false else limited d (n-(m+1)) (P.item n) ^^ P.yes

theorem choice_time (d m : ℕ) : ComputableInPolyTime (choice P d m) encUnary encBool := by
  have h := P.polynomial
  have hi : ComputableInPolyTime (fun n : ℕ => n-(m+1)) encUnary encUnary :=
    .unary_sub' .id' (.const _)
  have ht : ComputableInPolyTime (fun n => (2*(P.item n).length+2)^(d+1))
      encUnary encUnary := by fun_prop
  have hp := computableInPolyTime_pIndexedCap.comp ((hi.prod h).prod ht)
  exact (ComputableInPolyTime.unary_le' .id' (.const m)).ite' (.const false)
    (ComputableInPolyTime.bool_xor.comp (hp.prod (.const P.yes)))

def test (m i : ℕ) := P.item (m+1+i)

def disagrees (D : Description) (d m : ℕ) :=
  ∀ i, test P m i ∈ D.language ↔ limited d i (test P m i) = false

theorem choice_item (d : ℕ) (hm : 4 ≤ m) (i : ℕ) :
    test P m i ∈ selected A B (choice P d m) ↔ limited d i (test P m i) = false := by
  change P.item (m+1+i) ∈
    (pick A B (choice P d m (P.item (m+1+i)).length)).language ↔ _
  rw [P.length _ (by omega),P.response _ (by omega),choice,
    ite_eq_right (by simp; omega),test,show m+1+i-(m+1) = i by omega]
  cases limited d i (P.item (m+1+i)) <;> cases P.yes <;> decide

theorem choose_fixed (ha : A.length = Polynomial.X) (hb : B.length = Polynomial.X)
    (d : ℕ) (hm : 4 ≤ m) :
    ∃ D : Description, D.length = Polynomial.X ∧ D.language = selected A B (choice P d m) ∧
      (∀ n, rows D n = rows (pick A B (choice P d m n)) n) ∧
      (∀ n ≤ m, rows D n = rows A n) ∧ disagrees P D d m := by
  have ht : uniformChoice (choice P d m) :=
    (choice_time P d m).comp ComputableInPolyTime.length_bits
  obtain ⟨D,hD,he,hr⟩ := selectable ha hb ht
  refine ⟨D,hD,he,hr,?_,?_⟩
  · intro n hn
    rw [hr,choice,ite_eq_left (by simp [hn])]
    rfl
  intro i
  rw [he]
  exact choice_item P d hm i

theorem cutoff_lower (hD : disagrees P D d m) (hm : 4 ≤ m) {u : ℕ} (hu : u ≤ d+2) :
    u < cutoff D (m+u) := by
  apply lt_of_not_ge
  rw [cutoff_le]
  rintro ⟨i,hi⟩
  have hh : (test P m i).length ≤ m+u := by
    rw [test,P.length _ (by omega)]
    omega
  have h₁ : pIndexed (i,test P m i) = true ↔ test P m i ∈ D.language := hi _ hh
  have h₂ := hD i.val
  rw [limited_eq _ (by omega)] at h₂
  have := h₁.trans h₂
  cases h : pIndexed (i,test P m i) <;> simp [h] at this

end Degree

end PrefixGeometry

end QGCT.Cycles
