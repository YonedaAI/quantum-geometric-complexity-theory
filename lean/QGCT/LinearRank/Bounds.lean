module

public import QGCT.LinearRank.Ceiling
public import QGCT.LinearRank.Subspaces

/-!
# The linear ceiling for subspace assignments

For a given gate it suffices to check the dimension increase over the
sum of its input spaces. Submodularity then bounds the charge in any
larger pool. Both real and natural gate allowances are supported.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical
open Cslib Cslib.Circuits
open Cslib.Circuits.Boolean (Op signature)
open Module

variable {n : ℕ} {b : ℝ}

theorem gateBound_iff_local {p : Rank (BooleanFunction n)} :
    GateBound p b ↔ 0 ≤ b ∧ ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
      p.value (insert (applyGate o v) (Set.range v)) ≤ p.value (Set.range v) + b := by
  constructor
  · intro g
    exact ⟨g.nonneg, fun o v => g.step _ o v (fun k => Set.mem_range_self k)⟩
  · rintro ⟨hb, h⟩
    refine ⟨hb, ?_⟩
    intro S o v hv
    have hg : p.gain {applyGate o v} (Set.range v) ≤ b := by
      rw [Rank.gain, Set.singleton_union, sub_le_iff_le_add']
      exact h o v
    have hs : Set.range v ⊆ S := by rintro _ ⟨k, rfl⟩; exact hv k
    have hu := (p.gain_anti _ hs).trans hg
    rw [Rank.gain, Set.singleton_union, sub_le_iff_le_add'] at hu
    exact hu

namespace Subspaces

variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]
  (U : BooleanFunction n → Submodule K E) [∀ f, FiniteDimensional K (U f)]

/-- The local condition uses at most two input spaces, including repeated inputs. -/
def Budget (b : ℝ) : Prop := ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
  dim (U (applyGate o v) ⊔ total U (Set.range v)) ≤ dim (total U (Set.range v)) + b

theorem gates (hb : 0 ≤ b) (hg : Budget U b) : GateBound (rank U) b := by
  apply gateBound_iff_local.mpr
  refine ⟨hb, fun o v => ?_⟩
  rw [rank_value, rank_value, total_insert]
  exact hg o v

theorem free (h : ∀ i : Fin n, U (Coverage.coord i) = ⊥) : (rank U).Free := by
  intro i
  rw [rank_value, total_singleton, h]
  simp [dim]

/-- The dimension of any assigned space is at most linear in the number
of input bits, over every division ring and in any ambient space. -/
theorem linear_bound (hb : 0 ≤ b) (hg : Budget U b)
    (h : ∀ i : Fin n, U (Coverage.coord i) = ⊥) (f : BooleanFunction n) :
    (finrank K (U f) : ℝ) ≤ (39258180 * (n : ℝ) + 6) * b := by
  have ht := (rank_ingleton U).singleton_bound (gates U hb hg) (free U h) f
  rw [rank_value, total_singleton] at ht
  exact ht

/-- Natural-number variant with the full gate inequality spelled out. -/
theorem linear_bound_nat (d : ℕ)
    (hg : ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
      finrank K ↥(U (applyGate o v) ⊔ total U (Set.range v)) ≤
        finrank K (total U (Set.range v)) + d)
    (h : ∀ i : Fin n, U (Coverage.coord i) = ⊥) (f : BooleanFunction n) :
    finrank K (U f) ≤ (39258180 * n + 6) * d := by
  have ht : Budget U d := by
    intro o v
    unfold dim
    exact_mod_cast hg o v
  exact_mod_cast linear_bound U (Nat.cast_nonneg d) ht h f

/-- The common background also gives an additive, simultaneous bound. -/
theorem pool_bound (hb : 0 ≤ b) (hg : Budget U b)
    (h : ∀ i : Fin n, U (Coverage.coord i) = ⊥) (S : Pool n) :
    (finrank K (total U S) : ℝ) ≤
      (39258180 * (n : ℝ) + 2 + 10592 * Fintype.card S) * b := by
  have ht := (rank_ingleton U).tuple_bound (gates U hb hg) (free U h) id S.toFinset
  simpa only [Set.coe_toFinset, Set.image_id, Set.toFinset_card, rank_value, dim] using ht

end Subspaces

end QGCT.LinearRank
