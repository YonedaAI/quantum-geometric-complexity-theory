module

public import QGCT.Cycles.SatCloudFiveCheck

/-!
# Independent guarded controls for a whole list of variable pins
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

namespace Census

namespace Marginal
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

def digit (u : BitString d) (j a v : ℕ) (z : Bool) :=
  release u j ((encNat v).take a) ((encNat v).drop a) z

theorem pin_atom (v : ℕ) (z : Bool) :
    pin (encNat v) z = encCNF (atom v z) := by
  simp only [atom,encCNF,Encoding.encList_singleton,Encoding.encProd_apply]
  rfl

theorem digit_length (u : BitString d) (j a v : ℕ) (z : Bool) :
    (digit u j a v z).length = (encCNF (atom v z)).length := by
  rw [digit,release_length,List.take_append_drop,pin_atom]

theorem digit_on (j a v d : ℕ) (z : Bool) :
    digit (on d) j a v z = encCNF (atom v z) := by
  rw [digit,release_ok,List.take_append_drop,pin_atom]
  exact fun _ _ _ => by simp [switches,on]

theorem digit_forced {u : BitString d} {v : ℕ} {z : Bool} {τ : ℕ → Bool}
    (hh : stable a τ) (hv : a ≤ (encNat v).length)
    (he : CNF.eval τ (formula (digit u j a v z ++ y)) = true) :
    valid u j (5*a) ∧ CNF.eval τ (formula y) = true := by
  have hl : ((encNat v).take a).length = a := by rw [List.length_take,min_eq_left hv]
  unfold digit at he
  have hs := forced_controls (hh := by rwa [hl]) he
  rw [release_ok _ _ _ _ _ hs,List.take_append_drop,pin_atom,read_prefix,
    CNF.eval_append,Bool.and_eq_true] at he
  rw [hl] at hs
  exact ⟨hs,he.2⟩

def rowPins (u : BitString d) (a : ℕ) : ℕ → {r : ℕ} → (Fin r → ℕ) → BitString r → Word
  | _, 0, _, _ => []
  | j, _+1, V, z => digit u j a (V 0) (z 0) ++
      rowPins u a (j+5*a) (fun i => V i.succ) (fun i => z i.succ)

theorem unit_step (V : Fin (r+1) → ℕ) (z : BitString (r+1)) :
    encCNF (units V z) = encCNF (atom (V 0) (z 0)) ++
      encCNF (units (fun i => V i.succ) (fun i => z i.succ)) := by
  rw [← concat]
  simp [units,series,List.ofFn_succ]

theorem row_length (u : BitString d) (a j : ℕ) (V : Fin r → ℕ) (z : BitString r) :
    (rowPins u a j V z).length = (encCNF (units V z)).length := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => rw [rowPins,List.length_append,digit_length,ih,unit_step,List.length_append]

theorem row_on (d a j : ℕ) (V : Fin r → ℕ) (z : BitString r) :
    rowPins (on d) a j V z = encCNF (units V z) := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih => rw [rowPins,digit_on,ih,unit_step]

theorem row_layout (k a j : ℕ) (V : Fin r → ℕ) (z : BitString r) :
    Layout (fun u : BitString (k+1) => rowPins u a j V z) := by
  induction r generalizing j with
  | zero => exact constant_layout _ _
  | succ r ih =>
    simp only [rowPins]
    exact append_layout (release_layout k j ((encNat (V 0)).take a) ((encNat (V 0)).drop a) (z 0))
      (ih (j+5*a) (fun i => V i.succ) (fun i => z i.succ))
      (fun u => digit_length u j a (V 0) (z 0))

theorem row_forced {u : BitString d} {τ : ℕ → Bool} {V : Fin r → ℕ} {z : BitString r}
    (hs : stable a τ) (hV : ∀ i, a ≤ (encNat (V i)).length)
    (he : CNF.eval τ (formula (rowPins u a j V z ++ y)) = true) :
    valid u j (r*(5*a)) := by
  induction r generalizing j with
  | zero => intro i hi hi';rw [zero_mul] at hi';omega
  | succ r ih =>
    rw [rowPins,List.append_assoc] at he
    obtain ⟨hc,ht⟩ := digit_forced hs (hV 0) he
    have hh := ih (fun i => hV i.succ) ht
    intro i hi hi'
    rw [add_mul,one_mul] at hi'
    by_cases h : i < j+5*a
    · exact hc _ hi h
    exact hh _ (by omega) (by omega)


end Marginal

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
