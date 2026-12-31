module

public import QGCT.Gap.BranchBinary

/-!
# Two local tests at the distinguished input

The mixed test requires a change at a given row and at least one
nonconstant cofactor. The strong test requires a change there and
two nonconstant cofactors. Neither test is true of an input wire.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Branch

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {x : BitString n} {f g : BooleanFunction (n+1)} {a : Bool}

def cof (a : Bool) (f : BooleanFunction (n+1)) : BooleanFunction n := f ∘ withBit a
def side (a : Bool) (S : Pool (n+1)) : Pool n := cof a '' S

def Flat (a : Bool) (f : BooleanFunction (n+1)) := ∃ b, cof a f = fun _ => b
def Change (x : BitString n) (f : BooleanFunction (n+1)) := cof false f x ≠ cof true f x

def Mixed (x : BitString n) (f : BooleanFunction (n+1)) :=
  Change x f ∧ ¬(Flat false f ∧ Flat true f)

def Strong (x : BitString n) (f : BooleanFunction (n+1)) :=
  Change x f ∧ ∀ a, ¬Flat a f

def Literal (f : BooleanFunction (n+1)) :=
  (∀ a, Flat a f) ∧ (∃ x, Change x f)

def neg (f : BooleanFunction (n+1)) : BooleanFunction (n+1) := fun x => !(f x)

theorem not_flat (a : Bool) {x y : BitString n} (he : cof a f x ≠ cof a f y) :
    ¬Flat a f := by
  rintro ⟨b,hb⟩
  exact he (by rw [hb])

theorem flat_neg (h : Flat a f) : Flat a (neg f) := by
  obtain ⟨b,hb⟩ := h
  exact ⟨!b,funext fun x => congrArg Bool.not (congrFun hb x)⟩

theorem neg_change (h : Change x (neg f)) : Change x f :=
  fun he => h (congrArg Bool.not he)

theorem mixed_neg (h : Mixed x (neg f)) : Mixed x f :=
  ⟨neg_change h.1,fun h' => h.2 ⟨flat_neg h'.1,flat_neg h'.2⟩⟩

theorem strong_neg (h : Strong x (neg f)) : Strong x f :=
  ⟨neg_change h.1,fun a h' => h.2 a (flat_neg h')⟩

theorem Strong.mixed (h : Strong x f) : Mixed x f := ⟨h.1,fun hf => h.2 false hf.1⟩

theorem mixed_input (x : BitString n) (h : f ∈ inputs (n+1)) : ¬Mixed x f := by
  obtain ⟨i,rfl⟩ := h
  induction i using Fin.cases with
  | zero => exact fun h' => h'.2 ⟨⟨false,rfl⟩,⟨true,rfl⟩⟩
  | succ j => exact fun h' => h'.1 (by simp [cof,withBit])

theorem complement_eq {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

theorem flat_all {a : Bool} (h : Flat a f) (he : ∀ x, Change x f) :
    ∀ b, Flat b f := by
  intro b
  by_cases hb : b = a
  · rwa [hb]
  obtain ⟨t,ht⟩ := h
  refine ⟨!t,funext fun y => complement_eq ?_⟩
  have hne : cof a f y ≠ cof b f y := by
    cases a <;> cases b <;> first | exact he y | exact (he y).symm | contradiction
  rwa [ht] at hne

theorem mixed_all (h : ∀ x, Mixed x f) (a : Bool) : ¬Flat a f := by
  intro he
  have hh := flat_all he (fun x => (h x).1)
  exact (h (fun _ => false)).2 ⟨hh false,hh true⟩

theorem change_mixed (hf : ¬Literal f) (h : Change x f) : Mixed x f := by
  refine ⟨h,fun ⟨hu,hv⟩ => hf ⟨?_,x,h⟩⟩
  rintro (_|_) <;> assumption

theorem literal_stuck (hf : Literal f) (s : Bool) :
    ∃ a, cof a f = fun _ => s := by
  obtain ⟨h,x,hx⟩ := hf
  obtain ⟨b,hb⟩ := h false
  obtain ⟨c,hc⟩ := h true
  have he : b ≠ c := by simpa only [Change,hb,hc] using hx
  have hh : b = s ∨ c = s := by cases b <;> cases c <;> cases s <;> simp_all
  rcases hh with rfl | rfl
  · exact ⟨false,hb⟩
  exact ⟨true,hc⟩

end QGCT.Gap.Slices.Branch
