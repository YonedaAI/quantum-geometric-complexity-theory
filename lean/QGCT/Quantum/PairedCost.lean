module

public import QGCT.Quantum.PairedLevy

/-!
# A large raw charge leaves room for the other operand
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

variable {d u y : Fin C.size} {l : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

include f hm hc ht

lemma other_charge {v : Wire (m*m) C.size} (hw : Wire.gate g ∈ incoming A)
    (hn : Wire.gate g ∉ waiver A) (hi : i ∈ omitted A) (hj : j ∈ omitted A)
    (ne : i ≠ j) (ei : Tags A i w) (ej : Tags A j v)
    (pi : w ∈ parents C (.gate g)) (pj : v ∈ parents C (.gate g))
    (hu : 2 < levy A k t i) :
    levy A k t j ≤ (if i ∈ scarce A then 0 else 1) +
      2*(if g ∈ crowded A then 1 else 0) + (if g ∈ paid A then 1 else 0) := by
  have hf := Grove.tax_large (hu.trans_le levy_le)
  have er := fee_raw f hm hc hi ei pi hf
  by_cases hs : i ∈ scarce A
  · have a := Pivotal.lonely f hm hc hs ei hw pi
    cases v with
    | gate d =>
      have h := second f hm hc ht a hj ej pj hn
      rw [levy,ite_eq_left h]
      exact Nat.zero_le _
    | input l =>
      obtain rfl := raw_eq ej
      have h : g ∈ crowded A := Pivotal.mem_crowded.mpr ⟨i,j,a,hj,ne,pj⟩
      have h' := (levy_le (k:=k) (t:=t)).trans (Grove.tax_after f hm hc a hj ne.symm ej pj)
      rw [ite_eq_left h] at h' ⊢
      omega
  rw [ite_eq_right hs]
  cases v with
  | gate d =>
    exact (gate_le hj ej).trans (by omega)
  | input l =>
    obtain rfl := raw_eq ej
    have ns : j ∉ scarce A := by
      intro h
      have a := Pivotal.lonely f hm hc h ej hw pj
      have h' := Grove.tax_after f hm hc a hi ne ei pi
      have : levy A k t i ≤ Grove.tax A i := levy_le
      split at h' <;> omega
    have h' := after_refund f hm hc (low_refund (refund_of_fee hs hf)) er hj ne.symm ns ej pj
    have h : levy A k t j ≤ 2 :=
      le_of_not_gt (fun he => (Grove.tax_large (he.trans_le levy_le)).not_ge h')
    by_cases h : g ∈ crowded A
    · rw [ite_eq_left h]
      omega
    rw [ite_eq_left (dry_entry f hw hn _ _ ne er pj h)]
    omega

omit f hm hc ht in
lemma first_price (i : Fin (m*m)) (k t : ℕ) :
    levy A k t i + (if i ∈ scarce A then 0 else 1) ≤ 4 := by
  have h : levy A k t i ≤ Grove.tax A i := levy_le
  split
  · exact h.trans Grove.tax_max
  next hn => have := Grove.tax_normal hn;omega

end QGCT.Quantum.Paired
