module

public import QGCT.Swap.Difference
public import QGCT.Cycles.SatCloudWeighted

/-!
# Unary coordinates and errors in a locally measured difference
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
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel

theorem fixed_layout (k : ℕ) : Layout (fun v : BitString (k+1) => encCNF (fixed v)) := by
  let d := k+1
  let F (v : BitString d) (i : Fin d) :=
    (Anchors.pin d i (v i)).relabel (liftName (width d))
  have he (v : BitString d) : fixed v = series (F v) := by
    simp [fixed,Anchors.fixedBits,F,series,CNF.relabel,List.map_ofFn,Function.comp_def]
  have hr (v : BitString d) (i : Fin d) : Regular (size d) 2 (F v i) := by
    intro C hc
    apply fixed_regular (by omega) v C
    rw [he,series]
    exact List.mem_flatten.mpr ⟨F v i,List.mem_ofFn.mpr ⟨i,rfl⟩,hc⟩
  change Layout (fun v : BitString d => encCNF (fixed v))
  simp only [he]
  refine series_layout (m:=block d) F (fun i => ⟨i,fun u v h => ?_⟩) (fun v i => ?_)
  · simp only [F,h]
  rw [Triples.block_length (hr v i),show (F v i).length = 1 by rfl,one_mul]
  rfl

theorem word_layout (hd : 0 < d) (i : ℕ) :
    Layout (fun v : BitString d => word v i) := by
  cases d with
  | zero => omega
  | succ d =>
    simp only [word,split,header,concat,List.append_assoc]
    refine append_layout (constant_layout _ _) ?_ (fun _ => rfl)
    refine append_layout (fixed_layout d) (constant_layout _ _) (n:=(d+1)*block (d+1)) ?_
    intro v
    rw [Triples.block_length (fixed_regular hd v)]
    have hh : (fixed v).length = d+1 := by simp [fixed,CNF.relabel,Anchors.bits_list]
    rw [hh]
    rfl

def errors (f : Word → Bool) (d : ℕ) :=
  mistakes (fun v : BitString d => response f (word v 1)) false

theorem error_bound (h : Threshold (response f) (length d) k) (hd : k+2*r < d) :
    (ball d r).card ≤ (errors f d).card :=
  mistake_bound (word_layout (by omega) 1) (fun v => word_length (by omega) v (.inl rfl)) h hd false

theorem error_at {v : BitString d} (he : v ∈ errors f d) :
    f (word v 2) = f (word v 1) ↔ bitParity v = true := by
  have hf := (mem_filter.mp he).2
  dsimp only at hf
  rw [reading] at hf
  revert hf
  cases f (word v 2) <;> cases f (word v 1) <;> cases bitParity v <;> decide
end QGCT.Swap
