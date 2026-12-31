module

public import QGCT.Gap.TupleSparseAddress

/-!
# A deterministic scalar certificate for every sparse table

The same scalar predicate works in the ordinary, price
and all exchange models. Its address needs just one plus
the binary logarithm of the number of queries.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


open Slices.Lift (Post batch_mono)
open Bundle (fiber mem_fiber anyOf anyOf_post total)
variable {F : Family k q R}

variable {f : BooleanFunction m}

def queries (n k t : ℕ) := 2*t*rounds n k

def extra (n k t : ℕ) := width (queries n k t)

structure Code (v : Fin k → BooleanFunction n) (f : BooleanFunction m) (t : ℕ) : Prop where
  family : ∃ F : Family k (2*t) (rounds n k), Separates v F ∧ Sections (answer v F) f
  forward : Bound {f} (Set.range v) 1 (rounds n k*k+1+6*queries n k t)
  reverse : Bound (Set.range v) {f} (queries n k t) (k*(rounds n k-1)+2)

theorem positive (n k : ℕ) : 0 < rounds n k := by unfold rounds; omega

theorem count_queries (n k t : ℕ) :
    Fintype.card (Query (2*t) (rounds n k)) = queries n k t := by
  simp [Query,queries,Nat.mul_comm]

theorem combine {F : Family k (2*t) (rounds n k)} (hF : Separates v F)
    (h : Address (answer v F) f) : Code v f t := by
  refine ⟨⟨F,hF,h.pieces⟩,?_,?_⟩
  · have hh := h.upper.trans (forward _ _)
    rwa [count_queries,one_mul,one_mul] at hh
  have hh := (recover hF (positive n k)).trans h.pieces.reduce
  rwa [count_queries,one_mul,one_mul,Nat.add_comm 2] at hh

theorem compile (hv : Weight v t) (ht : 0 < t) :
    ∃ f : BooleanFunction (n+extra n k t), Code v f t := by
  obtain ⟨F,hF⟩ := short hv ht
  let _ : Nonempty (Query (2*t) (rounds n k)) :=
    ⟨⟨⟨0,positive n k⟩,⟨0,by omega⟩⟩⟩
  obtain ⟨f,h⟩ := address (answer v F)
  have he : ∃ f : BooleanFunction (n+width (Fintype.card (Query (2*t) (rounds n k)))),
      Code v f t := ⟨f,combine hF h⟩
  rwa [count_queries] at he

theorem Code.extract (h : Code v f t) (i : Fin k) :
    ∃ ρ : Fin (rounds n k) → BitString n → BitString m,
      (∀ r, Slices.Cut.Simple (ρ r)) ∧
      ∀ x, v i x = true ↔ ∀ r, f (ρ r x) = true := by
  obtain ⟨F,hF,hs⟩ := h.family
  choose ρ hh he using fun r => hs (r,F r i)
  refine ⟨ρ,hh,fun x => ?_⟩
  rw [decode hF i]
  simp only [allOf,decide_eq_true_eq,mem_univ,true_implies]
  exact forall_congr' fun r => by rw [← he]; rfl

end Sparse

end QGCT.Gap.Tuple