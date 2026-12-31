module

public import QGCT.Gap.TupleIndicatorCut

/-!
# Recovering all coordinates lost by taking a union

An arbitrary selected union may cease to depend on some
old inputs. Each such vanished coordinate is another paid
pinned input on top of the full selector bill.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Indicator

open PairTests.Isolation
open Slices.Lift (Post)

variable {v : Fin k → BooleanFunction n} {f : BooleanFunction n}


open Slices

def domain (v : Fin k → BooleanFunction n) :=
  univ.filter fun j => ∃ i, Support.Uses (v i) j

def keep (f : BooleanFunction n) (x : BitString n) : BitString n :=
  fun i => if Support.Uses f i then x i else false

theorem keep_value (f : BooleanFunction n) (x : BitString n) : f (keep f x) = f x :=
  Support.agree (fun i hi => by simp [keep,hi])

def select (w : BitString (k+1)) (f : BooleanFunction n) := pin n w ∘ keep f

theorem select_simple (w : BitString (k+1)) (f : BooleanFunction n) :
    Cut.Simple (select w f) := by
  intro j hj
  cases j using Fin.addCases with
  | left j =>
    by_cases h : Support.Uses f j
    · exact ⟨j,fun x => by simp [select,pin,keep,h]⟩
    exact (hj ⟨false,funext fun x => by simp [select,pin,keep,h]⟩).elim
  | right j => exact (hj ⟨w j,funext fun x => by simp [select,pin]⟩).elim

theorem data_uses {j : Fin n} (hj : j ∈ domain v) :
    Support.Uses (mux v) (j.castAdd (k+1)) := by
  obtain ⟨i,x,hx⟩ := (mem_filter.mp hj).2
  let w := mark i.succ
  have h (z) : mux v (Fin.append z w) = v i z := congrFun (cofactor _ _) z
  refine ⟨Fin.append x w,?_⟩
  rw [Fin.append_left,← Fin.append_update_left,h,h]
  exact hx

theorem union_support (hv : ∀ i, ¬ Static (v i)) (w : BitString (k+1))
    (he : unionAt v w = f) (hf : ¬ Static f) :
    Lower f (mux v) ((domain v \ Support.support f).card + (k+1)) := by
  have hh : mux v ∘ select w f = f := by
    funext x
    exact (congrFun he (keep f x)).trans (keep_value f x)
  have hl : Cut.Live (select w f) (mux v) := fun ⟨b,h⟩ => hf ⟨b,hh.symm.trans h⟩
  apply lower (select_simple w f) hh hf
  let J := (domain v \ Support.support f).disjSum (univ : Finset (Fin (k+1)))
  have hs : J.image finSumFinEquiv ⊆ Cut.paid (select w f) {mux v} := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    cases j with
    | inl j =>
      have hu : j ∈ domain v ∧ ¬ Support.Uses f j := by simpa [J] using hj
      apply Cut.charge _ (Set.mem_singleton _) (data_uses hu.1) hl
      exact fun h => h ⟨false,funext fun x => by simp [select,pin,keep,hu.2]⟩
    | inr j =>
      apply Cut.charge _ (Set.mem_singleton _) (uses hv j) hl
      exact fun h => h ⟨w j,funext fun x => by simp [select,pin]⟩
  simpa [J,card_image_of_injective _ finSumFinEquiv.injective] using card_le_card hs

end Indicator

end QGCT.Gap.Tuple
