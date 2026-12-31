module

public import QGCT.Cycles.ProgramPrice
public import QGCT.Masking.Witness

/-!
# Universal witness complexity gives a compact rank representation

Computing the full monotone price predicate by an ordinary Boolean
circuit suffices to compute the original quantified function with only
one additional negation gate per visible input.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Quantified

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open Closure Marking
variable {n h g : ℕ}

open Masking
variable {f : BooleanFunction n}

theorem dual_size (n : ℕ) : complexity interpretation (dual (n:=n)) ≤ n := by
  let a : BitString n := fun _ => true
  have he : dual (n:=n) = (fun x => Fin.append (x ∘ id) (shift a x)) := by
    funext x
    have ha : shift a x=(fun i => !x i) := by
      funext i
      change (x i ^^ true)=_
      simp
    rw [ha]
    rfl
  rw [he]
  apply (complexity_append_le _ _).trans
  rw [complexity_wiring,zero_add]
  exact Moments.shift_size _

theorem restrict_size (f : BooleanFunction (n+n)) :
    Moments.size (f ∘ dual (n:=n)) ≤ n+Moments.size f :=
  (complexity_comp_le (I:=interpretation) dual (single f)).trans
    (Nat.add_le_add_right (dual_size _) _)

theorem decision_iff (v : BooleanFunction (n+h)) (x : BitString n) :
    decision n h (2^h) v x=true ↔ ∀ y : BitString h, v (Fin.append x y)=true := by
  rw [decision,decide_eq_true_eq,votes]
  have he : Fintype.card (BitString h)=2^h := by simp [BitString]
  rw [← he,← card_univ]
  constructor
  · intro h'
    have ha := Finset.eq_of_subset_of_card_le (filter_subset _ _) h'
    intro y
    exact (mem_filter.mp (show y∈univ.filter (fun y : BitString h =>
      v (Fin.append x y)=true) from ha.symm ▸ mem_univ y)).2
  intro h'
  exact card_le_card (fun y hy => mem_filter.mpr ⟨hy,h' y⟩)

theorem allInputs_decision (C : Verifier n h) (v : BooleanFunction (n+h))
    (hc : C.Computes interpretation (single v)) :
    allInputs C=decision n h (2^h) v := by
  funext x
  apply Bool.eq_iff_iff.mpr
  rw [decision_iff,allInputs,decide_eq_true_eq]
  apply forall_congr'
  intro y
  rw [hc]
  rfl

theorem witness_realized (f : BooleanFunction n) (h : ℕ) :
    ∃ C : Verifier n h, allInputs C=f ∧ C.size=witnessCost h (2^h) f := by
  obtain ⟨v,hv,hs⟩ := witnessCost_spec (b:=h) (t:=2^h) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by decide))) le_rfl f
  obtain ⟨C,hc,he⟩ := exists_computes_size_eq_complexity (I:=interpretation) (f:=single v)
  exact ⟨C,(allInputs_decision C v hc).trans hv,he.trans hs⟩

universe u

theorem witness_price (f : BooleanFunction n) (h : ℕ) :
    ∃ r b, r≤16*n+48*h+192*witnessCost h (2^h) f+20 ∧ b≤r ∧
      ∃ E : Form (Fin (n+n)) (Fin r), ∃ M : Set (Fin (n+n)) → Prop,
        Monotone M ∧ f=(fun x => decide (M (visible (dual x)))) ∧
        ∀ (K : Type u) [Field K], Realizes K E.pool b M := by
  obtain ⟨C,hc,hs⟩ := witness_realized f h
  obtain ⟨E,he⟩ := price.{u} C
  refine ⟨rows C,base C,?_,base_le C,E,enlarged C,enlarged_monotone C,
    hc.symm.trans (allInputs_eq C),he⟩
  rw [← hs]
  exact row_bound C

end Quantified

end Switching

end QGCT.Cycles
