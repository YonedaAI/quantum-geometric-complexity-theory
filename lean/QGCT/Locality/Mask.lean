module

public import QGCT.Locality.Rows

/-!
# Reversible random masking on any chosen subfamily of rows
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Locality

variable {n m k : ℕ}

structure Code (n : ℕ) where
  words : Set (BooleanFunction n)
  zero : (fun _ => false) ∈ words
  closed {f g} : f ∈ words → g ∈ words → plus f g ∈ words

namespace Code

variable (C : Code n)

def Cheap (b : ℕ) := ∀ f ∈ C.words, size f ≤ b

def Fits (R : Finset (BitString n)) (f : BooleanFunction n) :=
  ∃ u ∈ C.words, ∀ x ∈ R, u x = f x

def Full (R : Finset (BitString n)) := ∀ f, C.Fits R f

def shift (v : C.words) : C.words ≃ C.words where
  toFun u := ⟨plus v.val u.val,C.closed v.property u.property⟩
  invFun u := ⟨plus v.val u.val,C.closed v.property u.property⟩
  left_inv u := Subtype.ext (by funext x; simp [plus])
  right_inv u := Subtype.ext (by funext x; simp [plus])

theorem shuffle (r : Row n) (S : Pool n) (f : BooleanFunction n) (h : C.Fits r.points f) :
    ∑ u : C.words, r.charge S (plus f u.val) = ∑ u : C.words, r.charge S u.val := by
  obtain ⟨v,hv,he⟩ := h
  let e := C.shift ⟨v,hv⟩
  refine Eq.trans ?_ (Equiv.sum_comp e (fun u => r.charge S u.val))
  apply sum_congr rfl
  intro u _
  exact congrArg (· - r.value S) (r.agree S fun x hx => by
    change (f x ^^ u.val x) = (v x ^^ u.val x)
    rw [he x hx])

end Code

namespace Model

variable {I : Type*} [Fintype I] {b : ℕ} (p : Model n I)

theorem masked (J : Finset I) {S : Pool n} (hs : inputs n ⊆ S) (f : BooleanFunction n)
    (C : Code n) (hc : C.Cheap b) (hj : ∀ i ∈ J, C.Fits (p.row i).points f) :
    p.total J S f ≤ 2*(b:ℝ)+4 := by
  have he : ∑ u : C.words, p.total J S (plus f u.val) =
      ∑ u : C.words, p.total J S u.val := by
    unfold total
    rw [sum_comm,sum_comm (s := univ)]
    exact sum_congr rfl fun i hi => C.shuffle _ S f (hj i hi)
  have hv : ∑ _u : C.words, p.total J S f ≤ ∑ _u : C.words, (2*(b:ℝ)+4) := by
    calc
      _ ≤ ∑ u : C.words, (p.total J S (plus f u.val) + b + 4) := by
        apply sum_le_sum
        intro u _
        exact (p.reverse_step J hs f u.val).trans (by gcongr; exact hc _ u.property)
      _ = ∑ u : C.words, (p.total J S u.val + b + 4) := by simp only [sum_add_distrib,he]
      _ ≤ _ := by
        apply sum_le_sum
        intro u _
        have h : p.total J S u.val ≤ (b:ℝ) :=
          (p.cost J hs u.val).trans (Nat.cast_le.mpr (hc _ u.property))
        linarith
  let : Nonempty C.words := ⟨⟨_,C.zero⟩⟩
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ] at hv
  exact le_of_mul_le_mul_left hv (Nat.cast_pos.mpr Fintype.card_pos)

end Model

end QGCT.Locality
