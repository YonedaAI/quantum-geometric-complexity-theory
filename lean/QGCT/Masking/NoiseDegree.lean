module

public import QGCT.Masking.NoiseDegreeCriterion
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Agreement with ordinary polynomial degree over the binary field

The difference-based predicate Low (r+1) f is equivalent to the
existence of a representing polynomial of total degree at most r in
Mathlib's MvPolynomial. Repeated powers of Boolean inputs evaluate to
the same bit, so the reverse direction needs no multilinearity premise.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open MvPolynomial

namespace Noise

variable {n r s : ℕ} {f : BooleanFunction n}

def Represented (r : ℕ) (f : BooleanFunction n) : Prop :=
  ∃ P : MvPolynomial (Fin n) (ZMod 2), P.totalDegree ≤ r ∧
    ∀ x, eval (fun i => bit (x i)) P = bit (f x)

theorem represented_clip (h : Low (r+1) f) (S : Finset (Fin n)) :
    Represented r (fun x => f (clip S x)) := by
  induction S using Finset.induction_on generalizing f r with
  | empty =>
    refine ⟨C (bit (f (origin n))),by simp,fun x => ?_⟩
    have he : clip ∅ x = origin n := by funext; simp [clip,origin]
    simp [he]
  | @insert i S hi ih =>
    cases r with
    | zero =>
      refine ⟨C (bit (f (origin n))),by simp,fun x => ?_⟩
      simp [h.constant]
    | succ r =>
      obtain ⟨P,hP,hp⟩ := ih h
      obtain ⟨Q,hQ,hq⟩ := ih (f := diff f (oneBit i)) (r := r) (h _)
      rw [clip_insert f S i hi]
      refine ⟨P + X i * Q,(totalDegree_add _ _).trans (max_le hP ?_),fun x => ?_⟩
      · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X];omega)
      have he (a b : Bool) : bit (a && b) = bit a * bit b := by decide +revert
      rw [map_add,map_mul,eval_X,hp,hq,bit_xor,he]

theorem Low.represented (h : Low (r+1) f) : Represented r f := by
  have he (x : BitString n) : Noise.clip univ x = x := by funext; simp
  simpa [he] using represented_clip h univ

theorem FieldLow.weaken {K : Type*} [Field K] {p : BitString n → K}
    (h : FieldLow r p) (hr : r ≤ s) : FieldLow s p := by
  induction hr with
  | refl => exact h
  | step _ ih => exact ih.mono

theorem FieldLow.boolean (h : FieldLow r (fun x => bit (f x))) : Low r f := by
  induction r generalizing f with
  | zero => intro x;exact bit.injective ((h x).trans bit_false.symm)
  | succ r ih =>
    intro v
    apply ih
    have he (a b : Bool) : bit (a ^^ b) = bit b - bit a := by decide +revert
    have hh : (fun x => bit (diff f v x)) = increment (fun x => bit (f x)) v := by
      funext; exact he _ _
    rw [hh]
    exact h v

theorem bit_product (S : Finset (Fin n)) :
    FieldLow (#S+1) (fun x : BitString n => ∏ i ∈ S, bit (x i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using (FieldLow.const (n := n) 0 (1:ZMod 2))
  | @insert i S hi ih =>
    simp only [card_insert_of_notMem hi,prod_insert hi]
    exact ih.mul_linear (l := fun x => bit (x i)) (fun v x => bit_xor _ _)

theorem Represented.low (h : Represented r f) : Low (r+1) f := by
  obtain ⟨P,hP,hf⟩ := h
  apply FieldLow.boolean
  have he : (fun x => bit (f x)) = fun x =>
      ∑ m ∈ P.support, P.coeff m * ∏ i ∈ m.support, bit (x i) := by
    funext x
    rw [← hf,eval_eq]
    refine sum_congr rfl fun m _ => congrArg (P.coeff m * ·) (prod_congr rfl ?_)
    intro i hi
    have hn := Finsupp.mem_support_iff.mp hi
    cases x i <;> simp [hn]
  rw [he]
  apply FieldLow.sum _ (fun m x => P.coeff m * ∏ i ∈ m.support, bit (x i))
  intro m hm
  have hs : #m.support ≤ r := by
    refine le_trans ?_ ((le_totalDegree hm).trans hP)
    rw [Finsupp.sum]
    simpa using sum_le_sum (s := m.support) (fun i hi =>
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi) : 1 ≤ m i))
  exact ((bit_product m.support).weaken (Nat.succ_le_succ hs)).post
    (P.coeff m * ·) (fun x y => mul_sub _ x y)

theorem low_iff_represented : Low (r+1) f ↔ Represented r f :=
  ⟨Low.represented,Represented.low⟩

end Noise

end QGCT.Masking
