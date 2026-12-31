module

public import QGCT.Gap.GuardMaskSharp

/-!
# Complement symmetry on a named slice

A table and its complement are intertwined by an
involution fixing all observed coordinates precisely
when the table is balanced on each fiber.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



variable {S : Finset (Fin n)}

abbrev level (h : Wire n) (b : Bool) := {x // h x = b}

def label (h : Wire n) (S : Finset (Fin n)) (b : Bool) (x : level h b) :=
  BooleanSemantics.visible S x.val

def BalancedOn (S : Finset (Fin n)) (h : Wire n) :=
  ∀ a : ↥S → Bool,
    #{x | BooleanSemantics.visible S x = a ∧ h x = false} =
      #{x | BooleanSemantics.visible S x = a ∧ h x = true}

def flatten (h : Wire n) (S : Finset (Fin n)) (b : Bool) (a : ↥S → Bool) :
    {x // label h S b x = a} ≃ {x // BooleanSemantics.visible S x = a ∧ h x = b} where
  toFun x := ⟨x.val.val,x.property,x.val.property⟩
  invFun x := ⟨⟨x.val,x.property.2⟩,x.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem match_levels (hb : BalancedOn S h) :
    ∃ e : level h false ≃ level h true,
      ∀ x, label h S true (e x) = label h S false x := by
  have hh (a : ↥S → Bool) : Nonempty ({x // label h S false x = a} ≃
      {x // label h S true x = a}) := by
    let A := {x // BooleanSemantics.visible S x = a ∧ h x = false}
    let B := {x // BooleanSemantics.visible S x = a ∧ h x = true}
    have he : Fintype.card A = Fintype.card B := by
      simpa only [A,B,Fintype.card_subtype] using hb a
    exact ⟨(flatten h S false a).trans ((Fintype.equivOfCardEq he).trans (flatten h S true a).symm)⟩
  let e := fun a => Classical.choice (hh a)
  exact ⟨Equiv.ofFiberEquiv e,Equiv.ofFiberEquiv_map e⟩

def swap_levels (e : level h false ≃ level h true) (x : BitString n) :=
  if hx : h x = false then (e ⟨x,hx⟩).val
  else (e.symm ⟨x,Bool.eq_true_of_not_eq_false hx⟩).val

theorem swap_low (e : level h false ≃ level h true) (x : level h false) :
    swap_levels e x.val = (e x).val := by rw [swap_levels,dite_eq_left x.property]

theorem swap_high (e : level h false ≃ level h true) (x : level h true) :
    swap_levels e x.val = (e.symm x).val := by
  rw [swap_levels,dite_eq_right (by rw [x.property]; decide)]

theorem swap_involutive (e : level h false ≃ level h true) : Function.Involutive (swap_levels e) := by
  intro x
  cases he : h x with
  | false =>
    rw [swap_low e (⟨x,he⟩ : level h false),swap_high,e.symm_apply_apply]
  | true =>
    rw [swap_high e (⟨x,he⟩ : level h true),swap_low,e.apply_symm_apply]

theorem balanced_iff : BalancedOn S h ↔ SameSlices S h (Bool.not ∘ h) := by
  constructor
  · intro hb
    obtain ⟨e,he⟩ := match_levels hb
    refine ⟨Function.Involutive.toPerm _ (swap_involutive e),swap_involutive e,?_,?_⟩
    · funext x
      change h (swap_levels e x) = !(h x)
      cases hx : h x with
      | false => exact (by rw [swap_low e (⟨x,hx⟩ : level h false)]; exact (e _).property)
      | true => exact (by rw [swap_high e (⟨x,hx⟩ : level h true)]; exact (e.symm _).property)
    funext x
    change BooleanSemantics.visible S (swap_levels e x) = BooleanSemantics.visible S x
    cases hx : h x with
    | false =>
      rw [swap_low e (⟨x,hx⟩ : level h false)]
      exact he _
    | true =>
      rw [swap_high e (⟨x,hx⟩ : level h true)]
      have hn := he (e.symm (⟨x,hx⟩ : level h true))
      rw [e.apply_symm_apply] at hn
      exact hn.symm
  intro hs a
  have he := hs.count (fun y b => decide (y = a ∧ b = false))
  simpa [Phase.count,Quantum.accepting] using he

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
