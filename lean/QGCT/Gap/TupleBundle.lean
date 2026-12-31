module

public import QGCT.Gap.TupleProbeOptimal
public import QGCT.Gap.CutExtension

/-!
# Repeated columns with private enables

Each occurrence of a column has its own independent enable
bit. The enabled family is injective and consists of paid
signals even if the original columns included projections.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Bundle

open PairTests.Isolation (Static nonstatic_values)
open Indicator (pin mark blank mux cofactor active inactive)
open Slices

variable {v : Fin d → BooleanFunction n} {π : Fin k → Fin d}
  {i j : Fin k} {l : Fin d}


def trim (n k : ℕ) (x : BitString (n+k)) : BitString n := x ∘ Fin.castAdd k

def key (n : ℕ) (i : Fin k) (x : BitString (n+k)) : Bool := x (Fin.natAdd n i)

def guard (v : Fin d → BooleanFunction n) (π : Fin k → Fin d) (i : Fin k) :
    BooleanFunction (n+k) := meetBit (key n i) (v (π i) ∘ trim n k)

def feed (n k : ℕ) (x : BitString n) : BitString (n+k) := Fin.append x (fun _ => true)

@[simp] theorem guarded (v : Fin d → BooleanFunction n) (π : Fin k → Fin d)
    (i : Fin k) (x : BitString n) (a : BitString k) :
    guard v π i (Fin.append x a) = (a i && v (π i) x) := by
  have he : Fin.append x a ∘ Fin.castAdd k = x := funext (Fin.append_left _ _)
  simp [guard,meetBit,key,trim,he]

theorem pull (v : Fin d → BooleanFunction n) (π : Fin k → Fin d) (i : Fin k) :
    guard v π i ∘ feed n k = v (π i) := by funext x; simp [feed]

theorem simple (n k : ℕ) : Cut.Simple (feed n k) := by
  intro i hi
  cases i using Fin.addCases with
  | left i => exact ⟨i,fun x => Fin.append_left _ _ _⟩
  | right i => exact (hi ⟨true,funext fun x => by simp [feed]⟩).elim

theorem live (hv : ∀ i, ¬ Static (v i)) (π : Fin k → Fin d) (i : Fin k) :
    Cut.Live (feed n k) (guard v π i) := by
  rintro ⟨b,h⟩
  exact hv _ ⟨b,(pull _ _ _).symm.trans h⟩

theorem nonconstant (hv : ∀ i, ¬ Static (v i)) (π : Fin k → Fin d) (i : Fin k) :
    ¬ Static (guard v π i) := by
  rintro ⟨b,h⟩
  apply live hv π i
  rw [h]
  exact ⟨_,rfl⟩

theorem uses (hv : ∀ i, ¬ Static (v i)) (π : Fin k → Fin d) (i : Fin k) :
    Support.Uses (guard v π i) (Fin.natAdd n i) := by
  obtain ⟨x,hx⟩ := nonstatic_values (hv (π i)) true
  let a : BitString k := fun _ => true
  refine ⟨Fin.append x a,?_⟩
  rw [Fin.append_right,← Fin.append_update_right,guarded,guarded]
  simp [a,hx]

theorem injective (hv : ∀ i, ¬ Static (v i)) (π : Fin k → Fin d) :
    Function.Injective (guard v π) := by
  intro i j he
  obtain ⟨x,hx⟩ := nonstatic_values (hv (π i)) true
  by_contra hn
  have hh := congrFun he (Fin.append x (fun l => decide (i=l)))
  simp [hx,hn] at hh

theorem paid (hv : ∀ i, ¬ Static (v i)) (π : Fin k → Fin d) (j : Fin k) :
    guard v π j ∉ inputs _ := by
  rintro ⟨a,h⟩
  cases a using Fin.addCases with
  | left a =>
    have hx := congrFun h (Fin.append (fun _ => true) (fun _ => false))
    simp at hx
  | right a =>
    obtain ⟨x,hx⟩ := nonstatic_values (hv (π j)) false
    have hh := congrFun h (Fin.append x (fun _ => true))
    simp [hx] at hh

end Bundle

end QGCT.Gap.Tuple