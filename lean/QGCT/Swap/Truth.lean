module

public import QGCT.Swap.Probe

/-!
# Only the middle selector evaluates the parity signal
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}

def witness (v : BitString d) (b : Bool) (u : ℕ) :=
  if 4 < u then assign (fun _ : Fin d => true) v u
  else if u = 2 then b else decide (u = 1)

theorem witness_state (hd : 0 < d) (v : BitString d) (b : Bool) (i : ℕ) :
    witness v b (parity d i) = partialParity (fun _ => true) v i := by
  have := gap d
  rw [witness,ite_eq_left (by unfold Catalog.Split.Parity.parity;omega),at_parity]

theorem witness_data (hd : 0 < d) (v : BitString d) (b : Bool) (i : Fin d) :
    witness v b (data d i) = v i := by
  have := gap d
  rw [witness,ite_eq_left (by unfold data;omega),at_data]

theorem witness_links (hd : 0 < d) (v : BitString d) (b : Bool) :
    CNF.eval (witness v b) (Anchors.links d) = true := by
  simp only [Anchors.links,eval_series,eval_link,witness_state hd,witness_data hd]
  exact Catalog.Split.Parity.next _ _

theorem end_bit (hd : 0 < d) (v : BitString d) (b : Bool) :
    witness v b (parity d d) = bitParity v := by
  rw [witness_state hd,last]
  simp [dotProduct,bitParity,Bool.mul_eq_and]

theorem reads (v : BitString d) (i : ℕ) :
    word v i ∈ sat.language ↔ (record v i).Satisfiable := by
  rw [word,semantics,decode]
  exact CNF.satisfiable_relabel (Triples.addr_inj _) _

theorem low (v : BitString d) : word v 1 ∉ sat.language := by
  rw [reads]
  rintro ⟨τ,h⟩
  obtain ⟨_,hu,_,hv,_⟩ := (record_iff ..).mp h
  exact Bool.false_ne_true (hv.symm.trans hu)

theorem high (hd : 0 < d) (v : BitString d) : word v 4 ∈ sat.language := by
  rw [reads]
  exact ⟨witness v true,(record_iff ..).mpr ⟨rfl,rfl,rfl,rfl,
    by rw [witness_state hd,init],.inr rfl,witness_data hd v _,witness_links hd v _⟩⟩

theorem middle (hd : 0 < d) (v : BitString d) :
    word v 2 ∈ sat.language ↔ bitParity v = true := by
  rw [reads]
  constructor
  · rintro ⟨τ,h⟩
    obtain ⟨_,_,_,h₂,h₀,h₁,hv,hl⟩ := (record_iff ..).mp h
    have ht := h₁.resolve_right (by simp [h₂])
    apply (Anchors.truth v).mp
    rw [Anchors.source,semantics,decode]
    refine ⟨τ,?_⟩
    rw [Anchors.header,CNF.eval_append,Bool.and_eq_true,CNF.eval_append,Bool.and_eq_true,
      Anchors.eval_guard,Anchors.eval_fixed _ _ h₀]
    exact ⟨⟨hv,h₀,ht⟩,hl⟩
  intro h
  exact ⟨witness v false,(record_iff ..).mpr ⟨rfl,rfl,rfl,rfl,
    by rw [witness_state hd,init],.inl ((end_bit hd v _).trans h),
    witness_data hd v _,witness_links hd v _⟩⟩
end QGCT.Swap
