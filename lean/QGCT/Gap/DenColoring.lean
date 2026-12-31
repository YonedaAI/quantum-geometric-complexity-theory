module

public import QGCT.Gap.DenLoads

/-!
# Exact integer budgets from fractional list colorings

Assign one budget of color weight to every edge, respecting
the same budget at every incident vertex and color. Such an
assignment exists exactly when the price reaches the cost of
the program using one helper per edge.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate.Lists

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

variable {V E : Type} [Fintype E]

namespace Graph

structure Coloring (G : Graph n V E) (b : ℕ) (u : E → Color → ℕ) : Prop where
  supported : G.Supported u
  exact : ∀ e, row u e = b
  capacity : ∀ v c, G.port u v c ≤ b

variable (G : Graph n V E)

theorem price_coloring (b : ℕ) :
    (∃ p : SubmodPrice n b, G.size*b ≤ p.value (outputs G.family)) ↔
      ∃ u, G.Coloring b u := by
  rw [price_iff_pack]
  constructor
  · rintro ⟨w,hw,hh⟩
    obtain ⟨hr,hc⟩ := (G.bound_iff _).mp hw
    refine ⟨G.read w,G.read_support w,?_,hc⟩
    have ht := sum_eq_sum_iff_of_le (s:=univ) (fun e _ => hr e)
    rw [size,add_mul,G.total] at hh
    have he : ∑ e, row (G.read w) e = ∑ _e : E, b := by
      apply le_antisymm (sum_le_sum fun e _ => hr e)
      rw [sum_const,card_univ,smul_eq_mul]
      omega
    exact fun e => (ht.mp he) e (mem_univ _)
  rintro ⟨u,hu⟩
  obtain ⟨w,hw⟩ := G.read_surjective _ hu.supported
  refine ⟨w,(G.bound_iff _).mpr ?_,?_⟩
  · rw [hw]
    exact ⟨fun e => (hu.exact e).le,hu.capacity⟩
  rw [size,add_mul,G.total,hw,sum_congr rfl (fun e _ => hu.exact e),sum_const,card_univ,
    smul_eq_mul]

theorem maximum (hb : 0 < b) (hu : ∃ u, G.Coloring b u) :
    maximumPrice (outputs G.family) = G.size := by
  obtain ⟨p,hp⟩ := (G.price_coloring b).mpr hu
  refine le_antisymm ((Voting.maximum_cost _).trans (by exact_mod_cast G.upper)) ?_
  refine le_trans ?_ (price_le_maximum p hb _)
  rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast hp

theorem budget (he : maximumPrice (outputs G.family) = G.size) (hb : 0 < b) :
    (∃ p : SubmodPrice n b, (p.value (outputs G.family):ℝ)/b = maximumPrice (outputs G.family)) ↔
      ∃ u, G.Coloring b u := by
  rw [← G.price_coloring]
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p,?_⟩
    rw [he,div_eq_iff (Nat.cast_pos.mpr hb).ne'] at hp
    exact_mod_cast hp.ge
  rintro ⟨p,hp⟩
  refine ⟨p,le_antisymm (price_le_maximum p hb _) ?_⟩
  rw [he,le_div_iff₀ (Nat.cast_pos.mpr hb)]
  exact_mod_cast hp

theorem ordinary (he : maximumPrice (outputs G.family) = G.size) :
    poolCost (outputs G.family) = G.size := by
  have ht := Voting.maximum_cost (outputs G.family)
  rw [he,Nat.cast_le] at ht
  exact le_antisymm G.upper ht

theorem reserve (he : maximumPrice (outputs G.family) = G.size) (R N : ℕ) :
    Slices.Cut.reserveCost (outputs G.family) R N = N * G.size := by
  rw [Polarity.reserve_original]
  apply le_antisymm ((batchCost_upper _ _).trans (Nat.mul_le_mul_left _ G.upper))
  have h := ((bounded_overhead (outputs G.family)).choose_spec N).1
  rw [he] at h
  exact_mod_cast h

end Graph

end QGCT.Gap.Cover.Separate.Lists
