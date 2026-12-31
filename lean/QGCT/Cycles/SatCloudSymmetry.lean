module

public import QGCT.Cycles.SatCloudCancellation

/-!
# A raw variable-pair symmetry under arbitrary invariant constraints

An encoded first address bit is exchanged wherever it is present.
An empty address stays empty, so the constraints require both zero
and one to be true. The remaining address pairs can carry independent
marks, with equal signs within each pair.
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

def mate (i : ℕ) := if i%2=0 then i+1 else i-1

theorem mate_twice : Function.Involutive mate := by
  intro i
  unfold mate
  split_ifs <;> omega

theorem mate_bit (b : Bool) (v : ℕ) :
    mate (Nat.bit (!b) v) = Nat.bit b v := by
  rw [Nat.bit_val,Nat.bit_val]
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,Bool.toNat_true,
    mate] <;> split <;> omega

theorem literal_mate (w : Word) (τ : ℕ → Bool) (h : τ 0 = τ 1) :
    Literal.eval (τ ∘ mate) (lit (exchange w)) = Literal.eval τ (lit w) := by
  match w with
  | [] | [true] | false::_ =>
    have he : (τ ∘ mate) 0 = τ 0 := h.symm
    simp only [Literal.eval,exchange,lit,Decoder.pair,Decoder.nat,Decoder.bool,undelimit,
      ofBits,List.foldr_nil,he]
  | true::b::w =>
    simp only [Literal.eval,exchange,lit,Decoder.pair,Decoder.nat,Decoder.bool,
      undelimit_true_cons_cons,dropDelimited_true_cons_cons,ofBits,List.foldr_cons,
      Function.comp_apply,mate_bit]

theorem clause_mate (w : Word) (τ : ℕ → Bool) (h : τ 0 = τ 1) :
    Clause.eval (τ ∘ mate) (clause (lift exchange w)) = Clause.eval τ (clause w) := by
  simp only [clause,lift_frames exchange_length,Clause.eval,List.any_map,Function.comp_def]
  exact congrArg (fun g => (frames w).any g) (funext fun s => literal_mate s τ h)

theorem formula_mate (x : Word) (τ : ℕ → Bool) (h : τ 0 = τ 1) :
    CNF.eval (τ ∘ mate) (formula (pairNames x)) = CNF.eval τ (formula x) := by
  simp only [parse,pairNames,lift_frames (lift_length exchange_length),CNF.eval,List.all_map,
    Function.comp_def]
  exact congrArg (fun g => (frames x).all g) (funext fun s => clause_mate s τ h)

structure Symmetric (H : (ℕ → Bool) → Prop) : Prop where
  nonempty : ∃ τ, H τ
  first : ∀ τ, H τ → τ 0 = true ∧ τ 1 = true
  closed : ∀ τ, H τ → H (τ ∘ mate)

def conditioned (H : (ℕ → Bool) → Prop) (x : Word) :=
  decide (∃ τ, H τ ∧ CNF.eval τ (formula x) = true)

variable {H : (ℕ → Bool) → Prop}

theorem Symmetric.preserved (h : Symmetric H) (x : Word) (hx : conditioned H x = true) :
    conditioned H (pairNames x) = true := by
  rw [conditioned,decide_eq_true_iff] at hx ⊢
  obtain ⟨τ,hτ,he⟩ := hx
  have hh := h.first τ hτ
  exact ⟨τ ∘ mate,h.closed τ hτ,(formula_mate x τ (hh.1.trans hh.2.symm)).trans he⟩

theorem Symmetric.invariant (h : Symmetric H) (x : Word) :
    conditioned H (pairNames x) = conditioned H x := by
  rw [Bool.eq_iff_iff]
  exact ⟨fun hx => by simpa only [paired_twice x] using h.preserved _ hx,h.preserved x⟩

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
