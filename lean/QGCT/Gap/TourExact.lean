module

public import QGCT.Gap.TourUpper

/-!
# Exact simultaneous NAND complexity on every finite simple graph

There is one gate per edge plus one per edge in a maximum
vertex-edge incidence matching. This is the minimum number of
gates under arbitrary sharing. Every batch size has the same cost
per copy, including with arbitrary restored reserves.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {i j : Fin n}

variable {F : Finset (Finset (Fin n))} {A B I J : Finset (Fin n)}

open Arc.Products

structure Optimal (S : Pool n) (d : ℕ) : Prop where
  upper : poolCost S ≤ d
  witness : ∃ p : SubmodPrice n 1, d ≤ p.value S

namespace Optimal

variable (h : Optimal S d)
include h

theorem reserve {Z : Multiset (Pool n)}
    (hr : Run (rules n) (Z + N • {∅}) (Z + N • {S}) c) : N*d ≤ c := by
  obtain ⟨p,hp⟩ := h.witness
  have hh := hr.reserve_bound (score_feasible p Nat.one_pos)
  rw [score_empty,sub_zero,score,Nat.cast_one,div_one] at hh
  exact (Nat.mul_le_mul_left N hp).trans (by exact_mod_cast hh)

theorem batch (N : ℕ) : batchCost S N = N*d := by
  obtain ⟨p,hp⟩ := h.witness
  apply le_antisymm ((batchCost_upper S N).trans (Nat.mul_le_mul_left _ h.upper))
  exact (Nat.mul_le_mul_left N hp).trans (by simpa using price_le_batch p Nat.one_pos S N)

theorem circuit : poolCost S = d := by simpa [batchCost_one] using h.batch 1

theorem maximum : maximumPrice S = d := by
  obtain ⟨p,hp⟩ := h.witness
  apply le_antisymm ((Voting.maximum_cost S).trans (by rw [h.circuit]))
  exact (Nat.cast_le.mpr hp).trans (by simpa using price_le_maximum p Nat.one_pos S)

theorem integral : ∃ p : SubmodPrice n 1, p.value S = d := by
  obtain ⟨p,hp⟩ := h.witness
  refine ⟨p,le_antisymm ?_ hp⟩
  have := price_le_batch p Nat.one_pos S 1
  simpa [batchCost_one,h.circuit] using this

theorem lower (p : Program signature n c) (hp : S ⊆ available interpretation p) : d ≤ c :=
  h.circuit ▸ poolCost_le p hp

end Optimal

theorem minmax (F : Finset (Finset (Fin n))) :
    IsGreatest (Set.range fun M : Matching F => M.chosen.card) (minimum F) ∧
    IsLeast (Set.range (weight F)) (minimum F) := by
  refine ⟨⟨matching F,?_⟩,minimum_spec F,?_⟩
  · rintro _ ⟨M,rfl⟩
    exact M.bound
  rintro _ ⟨I,rfl⟩
  exact minimum_le _ _

theorem Pairs.optimal (p : Pairs F) : Optimal (goals F) (F.card + minimum F) :=
  ⟨p.upper,p.certificate⟩

variable (G : SimpleGraph (Fin n))

def incidenceNumber := minimum (edges G)

theorem nand : Optimal (Arc.Products.nand G) (G.edgeSet.ncard + incidenceNumber G) := by
  have p : Pairs (edges G) := fun _ ha => edges_size ha
  rw [← edge_card]
  exact p.optimal

theorem nand_exact : poolCost (Arc.Products.nand G) = G.edgeSet.ncard + incidenceNumber G ∧
    maximumPrice (Arc.Products.nand G) = ↑(G.edgeSet.ncard + incidenceNumber G : ℕ) ∧
    ∀ N, batchCost (Arc.Products.nand G) N = N*(G.edgeSet.ncard + incidenceNumber G) :=
  ⟨(nand G).circuit,(nand G).maximum,(nand G).batch⟩

end QGCT.Gap.Library.Tournament
