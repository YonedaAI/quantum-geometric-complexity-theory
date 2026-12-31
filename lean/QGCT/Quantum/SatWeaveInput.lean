module

public import QGCT.Quantum.SatWeaveFold

/-!
# Block padding and both halves of Andreev’s input
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

def padded (n : ℕ) (x : BitString m) : BitString n :=
  fun i => if h : i.val < m then x ⟨i.val,h⟩ else false

lemma parity_padded (h : m ≤ n) (x : BitString m) : parity n (padded n x) = parity m x := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  have h₀ (i : Fin m) : padded (m+r) x (Fin.castAdd r i) = x i := by
    rw [padded,dite_eq_left (by simp)]
    rfl
  have h₁ (i : Fin r) : padded (m+r) x (Fin.natAdd m i) = 0 := by
    rw [padded,dite_eq_right (by simp)]
    rfl
  simp only [parity,parityOn_eq_sum,Fin.sum_univ_add,h₀,h₁,sum_const_zero,add_zero]

namespace Schema

variable (S : Schema)

abbrev length (m : ℕ) := 2^S.b + S.b*m

def rowInput (x : BitString (S.length m)) (j : S.Block) : BitString m :=
  fun i => x (andreevBlockVar S.b m j i)

def source (x : BitString (S.length m)) : S.Source :=
  fun j t => row (padded (S.p*S.c) (S.rowInput x j)) t

def data (x : BitString (S.length m)) : S.Table :=
  fun u v i => x (andreevTableIndex S.b m
    (BitString.equivFin S.b (S.split.merge (S.split.value.symm i) u v)))

lemma source_parity (h : m ≤ S.p*S.c) (x : BitString (S.length m)) (j : S.Block) :
    S.foldValue (S.source x) j = parity m (S.rowInput x j) :=
  (row_parity (padded (S.p*S.c) (S.rowInput x j))).trans (parity_padded h _)

lemma data_value (x : BitString (S.length m)) (y : BitString S.b) :
    S.data x (y ∘ S.split.left) (y ∘ S.split.right) (S.split.value (y ∘ S.split.low)) =
      x (andreevTableIndex S.b m (BitString.equivFin S.b y)) := by
  rw [data,S.split.value.symm_apply_apply,S.split.merge_split]

theorem andreev_iff (h : m ≤ S.p*S.c) (x : BitString (S.length m)) :
    (S.clauses (S.source x) (S.data x)).Satisfiable ↔ andreev S.b m x = true := by
  rw [sat_iff,answer]
  dsimp only
  rw [data_value,show S.foldValue (S.source x) = fun j => parity m (S.rowInput x j) from
    funext (S.source_parity h x)]
  rfl

lemma source_projection (j : S.Block) (t : S.Slot) :
    Projection (fun x : BitString (S.length m) => S.source x j t) := by
  intro i
  let r : Fin (S.p*S.c) := finProdFinEquiv (t,i)
  by_cases h : r.val < m
  · refine .inr ⟨andreevBlockVar S.b m j ⟨_,h⟩,fun x => ?_⟩
    change padded _ (S.rowInput x j) r = _
    rw [padded,dite_eq_left h]
    rfl
  refine .inl ⟨false,fun x => ?_⟩
  change padded _ (S.rowInput x j) r = _
  rw [padded,dite_eq_right h]

lemma data_projection (u : S.Left) (v : S.Right) :
    Projection (fun x : BitString (S.length m) => S.data x u v) :=
  fun i => .inr ⟨andreevTableIndex S.b m
    (BitString.equivFin S.b (S.split.merge (S.split.value.symm i) u v)),fun _ => rfl⟩

end Schema

end QGCT.Quantum.SatWeave
