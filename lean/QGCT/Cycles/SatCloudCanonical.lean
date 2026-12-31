module

public import QGCT.Cycles.SatCloudScale

/-!
# A canonical one-bit control for every raw suffix

A false pin is repeated after all of the independent sign pins.
Changing the last sign of the repetition alone gives a contradictory
formula. The chosen raw input remains untouched. The padding and
the control preserve canonical encoding whenever the input is canonical.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Control

def filler₁ : CNF ℕ := [[(0,false),(0,true)]]
def filler₂ : CNF ℕ := [[(0,false),(0,true),(0,false)]]
def fill (p q : ℕ) :=
  series (fun _ : Fin p => filler₁) ++ series (fun _ : Fin q => filler₂)

theorem fill_length (p q : ℕ) : (encCNF (fill p q)).length = 21*p+31*q := by
  rw [fill,concat,List.length_append,series_length _ (r := 21) (fun _ => rfl),
    series_length _ (r := 31) (fun _ => rfl)]
  omega

theorem fill_eval (p q : ℕ) (τ : ℕ → Bool) : CNF.eval τ (fill p q) = true := by
  rw [fill,CNF.eval_append,Bool.and_eq_true,eval_series,eval_series]
  cases h : τ 0 <;> simp [filler₁,filler₂,Clause.eval,Literal.eval,h]

def pad (k : ℕ) := fill ((k - 31*((19*k)%21))/21) ((19*k)%21)

theorem pad_length (hk : 620 ≤ k) : (encCNF (pad k)).length = k := by
  rw [pad,fill_length]
  omega

theorem pad_eval (k : ℕ) (τ : ℕ → Bool) : CNF.eval τ (pad k) = true := fill_eval ..

def mark (z : BitString r) : BitString (r+1) := Fin.cons false z

def ctrl (V : Fin (r+1) → ℕ) (z : BitString r) (d : Bool) (k : ℕ) (x : Word) :=
  encCNF (units V (mark z)) ++ (encCNF (atom (V 0) d) ++ (encCNF (pad k) ++ x))

theorem canonical (V : Fin (r+1) → ℕ) (z : BitString r) (d : Bool) (k : ℕ)
    {x : Word} (hx : Canonical x) : Canonical (ctrl V z d k x) := by
  obtain ⟨φ,rfl⟩ := hx
  exact ⟨_,by unfold ctrl;rw [← concat,← concat,← concat]⟩

theorem ctrl_truth (V : Fin (r+1) → ℕ) (z : BitString r) (d : Bool) (k : ℕ) (x : Word) :
    ctrl V z d k x ∈ sat.language ↔
      d = false ∧ encCNF (units V (mark z)) ++ x ∈ sat.language := by
  rw [ctrl,semantics,semantics,read_prefix,read_prefix,read_prefix,read_prefix]
  simp only [CNF.eval_append,Bool.and_eq_true,units,eval_series,eval_atom,pad_eval,true_and]
  constructor
  · rintro ⟨τ,hτ,hd,he⟩
    exact ⟨hd.symm.trans (hτ 0),τ,hτ,he⟩
  rintro ⟨rfl,τ,hτ,he⟩
  exact ⟨τ,hτ,hτ 0,he⟩

theorem ctrl_fresh {V : Fin (r+1) → ℕ} (hV : Function.Injective V)
    (z : BitString r) (k : ℕ) {x : Word} (hf : ∀ i, V i ∉ (formula x).vars) :
    ctrl V z false k x ∈ sat.language ↔ x ∈ sat.language := by
  rw [ctrl_truth,fresh_units hV _ _ hf,eq_self,true_and]

theorem ctrl_dark (V : Fin (r+1) → ℕ) (z : BitString r) (k : ℕ) (x : Word) :
    ctrl V z true k x ∉ sat.language := fun h => Bool.false_ne_true ((ctrl_truth ..).mp h).1.symm

theorem ctrl_disjoint {V W : Fin (r+1) → ℕ} (hV : Function.Injective V)
    (hW : Function.Injective W) {z u : BitString r} {k l : ℕ} {x y : Word} {w : BitString n}
    (h₁ : Relay.row n (ctrl V z false k x) w = true)
    (h₂ : Relay.row n (ctrl W u false l y) w = true) : z = u := by
  have hh : mark z = mark u := (force_first hV h₁).symm.trans (force_first hW h₂)
  exact funext fun i => by simpa only [mark,Fin.cons_succ] using congrFun hh i.succ

end Control

end Suffix

end CloudGeometry

end QGCT.Cycles
