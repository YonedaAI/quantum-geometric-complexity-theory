module

public import QGCT.Cycles.ProgramVeto

/-!
# Exact prices for universal quantification over shared Boolean circuits

A program with n visible bits, h hidden bits and g De Morgan gates gives
one monotone instance on 2n marked bits using at most 16n+48h+192g+20
rows. The restriction to complementary pairs is true exactly when the
original circuit outputs true for every hidden assignment.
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

abbrev Verifier (n h : ℕ) := Circuit signature (n+h) 1

def allInputs (C : Verifier n h) : BooleanFunction n :=
  fun x => decide (∀ y : BitString h, C.eval interpretation (Fin.append x y) 0=true)

def enlarged (C : Verifier n h) : Set (Fin (n+n)) → Prop :=
  Veto.universal (system C.program (C.outputs 0)) (hidden n h C.size)

def readout (C : Verifier n h) : BooleanFunction (n+n) :=
  fun z => decide (enlarged C (visible z))

theorem enlarged_monotone (C : Verifier n h) : Monotone (enlarged C) :=
  Veto.monotone _ _

theorem enlarged_iff (C : Verifier n h) (x : BitString n) :
    enlarged C (visible (dual x)) ↔
      ∀ y : BitString h, C.eval interpretation (Fin.append x y) 0=true := by
  apply forall_congr'
  intro y
  rw [forced_eq]
  exact eq_comm

theorem allInputs_eq (C : Verifier n h) : allInputs C=readout C ∘ dual := by
  funext x
  simp only [allInputs,readout,Function.comp_apply,enlarged_iff]

theorem arity_bound (p : ProgramOf (n+h) g) (out : Wire (n+h) g) :
    (system (n:=n) (h:=h) p out).arity ≤ 8*g := by
  have he (r : Rule g) : Fintype.card ((system (n:=n) (h:=h) p out).premise r) ≤ 2 :=
    uses_bound _ _
  have h' := Finset.sum_le_sum (s:=univ) (fun r _ => he r)
  simp only [sum_const,card_univ,Rule,Fintype.card_prod,Fintype.card_fin,Pattern,
    Fintype.card_fun,Fintype.card_bool,smul_eq_mul] at h'
  exact h'.trans_eq (by ring)

def rows (C : Verifier n h) :=
  Veto.count (system C.program (C.outputs 0)) (hidden n h C.size)

def base (C : Verifier n h) :=
  Veto.base (system C.program (C.outputs 0)) (hidden n h C.size)

theorem base_le (C : Verifier n h) : base C≤rows C :=
  Veto.base_bound _ _

theorem row_bound (C : Verifier n h) : rows C≤16*n+48*h+192*C.size+20 := by
  have he := Veto.count_bound (system C.program (C.outputs 0)) (hidden n h C.size)
  have ha := arity_bound (n:=n) (h:=h) C.program (C.outputs 0)
  simp only [Signal,Wire.card,Fintype.card_prod,Fintype.card_bool,Rule,Pattern,
    Fintype.card_fun,Fintype.card_fin] at he
  unfold rows
  norm_num at he
  omega

universe u

theorem price (C : Verifier n h) :
    ∃ E : Form (Fin (n+n)) (Fin (rows C)), ∀ (K : Type u) [Field K],
      Realizes K E.pool (base C) (enlarged C) :=
  Veto.linear_price _ _

theorem restriction (C : Verifier n h) :
    ∃ E : Form (Fin (n+n)) (Fin (rows C)), ∀ (K : Type u) [Field K]
        (x : BitString n), IsLeast (ranks K E.pool (visible (dual x)))
          (base C + if allInputs C x then 1 else 0) := by
  obtain ⟨E,he⟩ := price.{u} C
  refine ⟨E,fun K _ x => ?_⟩
  simpa only [allInputs,decide_eq_true_eq,enlarged_iff] using he K (visible (dual x))

end Quantified

end Switching

end QGCT.Cycles
