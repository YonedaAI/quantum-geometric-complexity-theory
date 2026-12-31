module

public import QGCT.Gap.TupleRead

/-!
# Building a shared library of pieces of small truth tables

Partition the input rows into q+1 groups of at most b rows.
Every subset of one group has a common indicator wire.
No divisibility assumption on the row count is needed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {q : ℕ}

abbrev Layout (n q b : ℕ) := BitString n ↪ Fin (q+1) × Fin b

theorem rows (n : ℕ) : Fintype.card (BitString n) = 2^n := by
  simp [BitString]

theorem pack (n : ℕ) (hb : 0 < b) :
    Nonempty (Layout n (2^n / b) b) := by
  apply Function.Embedding.nonempty_of_card_le
  rw [rows,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.lt_mul_div_succ _ hb).le.trans_eq (Nat.mul_comm _ _)

theorem minterm (L : Layout n q b) (j : Fin (q+1)) (i : Fin b) :
    Synthesis interpretation (inputs n) {fun x => decide (L x = (j,i))} (2*n+1) := by
  by_cases h : ∃ x, L x = (j,i)
  · obtain ⟨x,hx⟩ := h
    rw [← hx]
    simpa [L.injective.eq_iff] using synthesis_minterm id x
  have he : (fun x => decide (L x = (j,i))) = (fun _ => false) := by
    funext x
    simp [show L x ≠ (j,i) from fun hx => h ⟨x,hx⟩]
  rw [he]
  exact (Synthesis.const false).mono Set.Subset.rfl Set.Subset.rfl (by omega)

def piece (L : Layout n q b) (j : Fin (q+1)) (p : BitString b) :
    BooleanFunction n :=
  fun x => decide (∃ i, p i = true ∧ L x = (j,i))

def library (L : Layout n q b) : Pool n :=
  Set.range fun z : Fin (q+1) × BitString b => piece L z.1 z.2

theorem piece_cost (L : Layout n q b) (j : Fin (q+1)) (p : BitString b) :
    Synthesis interpretation (inputs n) {piece L j p} (b*(2*n+2)+1) := by
  let I := univ.filter (fun i => p i = true)
  have h := Synthesis.exists_mem I (fun i x => decide (L x = (j,i))) (fun _ => 2*n+1)
    (fun i _ => minterm L j i)
  have hc := card_le_univ I
  rw [Fintype.card_fin] at hc
  have he := h.mono Set.Subset.rfl Set.Subset.rfl
    (show (∑ _i ∈ I, (2*n+1+1)) + 1 ≤ b*(2*n+2)+1 by simp; gcongr)
  apply he.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr ?_) le_rfl
  apply Set.mem_singleton_iff.mpr
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [piece,I]

theorem library_cost (L : Layout n q b) :
    Synthesis interpretation (inputs n) (library L) ((q+1)*2^b*(b*(2*n+2)+1)) := by
  have h := Synthesis.family (fun z : Fin (q+1) × BitString b => piece L z.1 z.2)
    (fun _ => b*(2*n+2)+1) (fun _ => piece_cost L _ _)
  simpa [library,rows] using h

def pattern (L : Layout n q b) (f : BooleanFunction n) (j : Fin (q+1)) : BitString b :=
  fun i => decide (∃ x, L x = (j,i) ∧ f x = true)

theorem reconstruct (L : Layout n q b) (f : BooleanFunction n) :
    (fun x => decide (∃ j ∈ univ, piece L j (pattern L f j) x = true)) = f := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [piece,pattern,decide_eq_true_eq,mem_univ,true_and]
  constructor
  · rintro ⟨j,i,⟨y,hy,hf⟩,hx⟩
    exact L.injective (hy.trans hx.symm) ▸ hf
  exact fun hx => ⟨(L x).1,(L x).2,⟨x,rfl,hx⟩,rfl⟩

end QGCT.Gap.Tuple
