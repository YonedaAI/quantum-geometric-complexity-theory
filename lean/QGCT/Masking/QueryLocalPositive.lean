module

public import QGCT.Masking.QueryLocalCollapse

/-!
# Positive cost detected by one input wire

The first nontrivial feature order already distinguishes the raw
odd-return profile from a rank-one matrix, without an asymptotic
margin or a lower bound on circuit size.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.PlaceGram

open Witness Fingerprint

variable {n q c s : ℕ} {ι : Type*} [Fintype ι]
    {R : BooleanFunction n → ι → BooleanFunction n} {D : Data n q}

theorem wire_rank (hn : 0 < n) (hq : 0 < q) (hc : 0 < c) (s : ℕ) :
    2 ≤ (Witness.gram (power n c q) (Table.circuits n s)).rank := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let i : Fin n := ⟨0,hn⟩
  let f : Table.circuits n s := ⟨fun x => x i,(Table.in_circuits _).mpr
    ((Synthesis.of_mem (s := inputs n) (f := fun x => x i) ⟨i,rfl⟩).complexity_le.trans (Nat.zero_le _))⟩
  let I : Fin 2 → masks n q :=
    ![⟨∅,by simp [masks]⟩,⟨{origin n},by simpa [masks] using (show 1 ≤ q from hq)⟩]
  let J : Fin 2 → Table.circuits n s × (Fin (j+1) → BitString n) :=
    ![(f,fun _ => origin n),(f,Fin.cons (fun _ => true) (fun _ => origin n))]
  let M := columns translates (j+1) q (Table.circuits n s)
  have hd : (M.submatrix I J).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [Matrix.submatrix_apply,M,columns,I,J,f,character,QGCT.Langlands.Arithmetic.walsh,
      Fin.prod_univ_succ,phaseSign,translates,shift,origin]
  have hh := Matrix.rank_submatrix_le M I J
    (ne_top_of_le_ne_top ENat.card_lt_top_of_finite.ne M.eRank_le_card_width)
  rw [Matrix.rank_of_det_ne_zero hd,Fintype.card_fin] at hh
  rw [(power_realized n (j+1) q).rank]
  exact hh

theorem positive (hn : 0 < n) (hq : 0 < q) (hc : 0 < c) (s : ℕ)
    (ha : Available R) (hd : Realizes R c D) :
    2 ≤ (Witness.gram D (Table.circuits n s)).rank :=
  (wire_rank hn hq hc s).trans (ha.rank hd _)

end Coherent.PlaceGram

end QGCT.Masking
