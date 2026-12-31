module

public import QGCT.Catalog.DeckCover
public import QGCT.Catalog.Deviation

/-!
# Packing amplifies the price loss at the universe

Apply the submodular inequality to a union of internal pools whose
pairwise intersections are exactly the supplied inputs and requested
outputs. The total universe deficit pays once for every additional
program beyond the first.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Deck

variable {I : Type} {A B : Pool m}

open QGCT.LinearRank (Rank GateBound)
open Cross (error error_square error_inputs error_full error_minimum)
open Sparse (outputs)

variable {S : Pool m} {U : I → Pool m} {p : Rank (BooleanFunction m)} {b : ℝ}

def total (U : I → Pool m) (T : Finset I) : Pool m :=
  {f | ∃ a ∈ T, f ∈ U a}

theorem total_insert (U : I → Pool m) (T : Finset I) (a : I) :
    total U (insert a T) = U a ∪ total U T := by
  ext f
  simp [total]

theorem Independent.intersection (h : Independent S U) {T : Finset I}
    (ht : T.Nonempty) {a : I} (ha : a ∉ T) :
    U a ∩ total U T = S ∪ inputs m := by
  ext f
  constructor
  · rintro ⟨hf,z,hz,hu⟩
    rw [← h.shared a z (show a ≠ z by rintro rfl; exact ha hz)]
    exact ⟨hf,hu⟩
  intro hf
  obtain ⟨z,hz⟩ := ht
  exact ⟨h.contains a hf,z,hz,h.contains z hf⟩

theorem Independent.sum (h : Independent S U) (g : GateBound p b) (hf : p.value (inputs m) = 0)
    (T : Finset I) (ht : T.Nonempty) :
    error p b (total U T) + ((T.card : ℝ)-1)*error p b S ≤ 0 := by
  induction T using Finset.induction_on with
  | empty => simp at ht
  | @insert a T ha ih =>
    rw [total_insert,Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    have hu := error_full g hf (h.full a)
    by_cases hn : T.Nonempty
    · have he := error_square p b (U a) (total U T)
      rw [h.intersection hn ha,error_inputs hf] at he
      linarith only [ih hn,he,hu]
    rw [Finset.not_nonempty_iff_eq_empty.mp hn,show total U ∅ = ∅ from by ext; simp [total]]
    simpa using hu

theorem Independent.penalty [Fintype I] [Nonempty I] (h : Independent S U)
    (g : GateBound p b) (hf : p.value (inputs m) = 0) :
    ((Fintype.card I : ℝ)-1) * (p.value S - (outputs S : ℝ)*b) ≤
      (poolCost (Set.univ : Pool m) : ℝ)*b - p.value Set.univ := by
  have hs := h.sum g hf Finset.univ Finset.univ_nonempty
  rw [Finset.card_univ] at hs
  have ht := error_minimum g hf (total U Finset.univ)
  have he : error p b Set.univ = p.value Set.univ -
      (poolCost (Set.univ : Pool m) : ℝ)*b := by
    have hv := Sparse.add_helpers (Set.univ : Pool m)
    rw [Sparse.internal_helpers (Cross.universal m),Nat.add_zero] at hv
    rw [error,hv]
  rw [he] at ht
  rw [show error p b S = p.value S - (outputs S : ℝ)*b from rfl] at hs
  linarith only [ht,hs]

theorem pair_penalty {n : ℕ} (S : Pool m) (hn : n + 4*S.ncard ≤ m)
    (hl : 1 < n.choose 2) (hc : n.choose 2 < 2^(m-n))
    (g : GateBound p b) (hf : p.value (inputs m) = 0) :
    ((n.choose 2 : ℝ)-1) * (p.value S - (outputs S : ℝ)*b) ≤
      (poolCost (Set.univ : Pool m) : ℝ)*b - p.value Set.univ := by
  obtain ⟨A,hA⟩ := packing S hn hl hc
  have : Nonempty (Pair n) := Fintype.card_pos_iff.mp (by rw [pair_count]; omega)
  simpa only [pair_count] using hA.penalty g hf

end Deck

end QGCT.Catalog
