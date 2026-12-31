module

public import QGCT.Catalog.Budgeted

/-!
# Agreement on a prescribed initial range and a one-swap ambiguity

Keep the true gate ideals up to an arbitrary fixed budget in addition
to the global constraints. A single swap of adjacent physical input
wires still suffices for a price certificate of the original nonuniform
circuit problem, comparing the same target before and after that swap.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

open Tail Cslib.Complexity Cslib.Encoding

/-- An isomorphism moving at most two neighboring input positions. -/
def Neighbor (p q : Price m) := ∃ σ, Near σ ∧ ∀ S, q.value (move σ S) = p.value S

theorem Neighbor.conjugate {p q : Price m} (h : Neighbor p q) : Conjugate p q := by
  obtain ⟨σ,_,hσ⟩ := h
  exact ⟨σ,hσ⟩

/-- Agreement on every request omitting the same pair of physical inputs. -/
theorem Neighbor.off_pair {p q : Price m} (h : Neighbor p q) :
    ∃ a : ℕ, ∀ S : Pool m,
      (∀ f ∈ S, ∀ x y, (∀ i : Fin m, i.val ≠ a → i.val ≠ a+1 → x i = y i) →
        f x = f y) → p.value S = q.value S := by
  obtain ⟨σ,hσ,he⟩ := h
  obtain ⟨a,ha⟩ := hσ.outside
  refine ⟨a,fun S hs => ?_⟩
  have hu : move σ S = S := by
    have hf : ∀ f ∈ S, rename σ f = f :=
      fun f h => funext fun x' => by
        exact hs f h _ _ (fun i h₁ h₂ => congrArg x' (ha i h₁ h₂))
    apply Set.Subset.antisymm
    · rintro _ ⟨f,h,rfl⟩
      rw [hf f h]
      exact h
    exact fun f h => ⟨f,h,hf f h⟩
  rw [← he,hu]

/-- Simultaneous initial agreement, isomorphism and common high data. -/
structure Matched (k : ℕ) (p q : Price m) : Prop where
  left : Initial p k
  right : Initial q k
  near : Neighbor p q
  high : 14 ≤ m → CommonAt p ∧ CommonAt q

theorem matched (k : ℕ) (f : BooleanFunction m) :
    ∃ p q : Price m, Matched k p q ∧
      p.value {f} = min (complexity interpretation (single f)) k ∧
      complexity interpretation (single f) ≤ swaps m * q.value {f} + overhead m := by
  obtain ⟨σ,hσ,hd⟩ := one_adjacent f
  refine ⟨normalize (paid f k),normalize (paid (rename σ f) k),
    ⟨(paid_initial _ _).normalize_price,(paid_initial _ _).normalize_price,
      ⟨σ,hσ,normalize_move σ f k⟩,fun hm => ⟨normalize_high hm _,normalize_high hm _⟩⟩,?_,?_⟩
  · rw [normalize_small,paid_self]
  rw [normalize_small]
  exact hd.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (paid_lower _ _ _)) _)

/-- Initial budgets may vary arbitrarily with the input length. -/
theorem matched_language (L : Language Bool) (k : ℕ → ℕ) :
    ∃ p q : Prices, (∀ m, Matched (k m) (p m) (q m)) ∧
      (∀ m, slicePrice p L m = min (complexity interpretation (single (L.slice m))) (k m)) ∧
      (∀ m, complexity interpretation (single (L.slice m)) ≤
        swaps m * slicePrice q L m + overhead m) ∧
      (PolynomiallyBounded (slicePrice q L) ↔ L ∈ PPolyOn encBits) := by
  choose p q hm using fun m => matched (k m) (L.slice m)
  refine ⟨p,q,fun m => (hm m).1,fun m => (hm m).2.1,fun m => (hm m).2.2,
    ⟨fun hq => ?_,fun h => price_polynomial_of_PPoly h q⟩⟩
  have hu : PolynomiallyBounded (fun m => m*m * slicePrice q L m + overhead m) := by
    unfold overhead
    fun_prop
  rw [mem_PPolyOn_encBits_iff,mem_PPoly]
  exact hu.mono_of_le (fun m => (hm m).2.2.trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (swaps_le m)) _))

/-- For every prescribed polynomial budget, recovering polynomial
boundedness from the matched data is equivalent to the original question. -/
theorem PPoly_iff_matched (L : Language Bool) {k : ℕ → ℕ} (hk : PolynomiallyBounded k) :
    L ∈ PPolyOn encBits ↔
      ∀ p q : Prices, (∀ m, Matched (k m) (p m) (q m)) →
        (PolynomiallyBounded (slicePrice p L) ↔ PolynomiallyBounded (slicePrice q L)) := by
  constructor
  · exact fun h p q _ => iff_of_true (price_polynomial_of_PPoly h p) (price_polynomial_of_PPoly h q)
  intro h
  obtain ⟨p,q,hm,hp,_,he⟩ := matched_language L k
  apply he.mp
  apply (h p q hm).mp
  exact hk.mono_of_le (fun m => (hp m).le.trans (min_le_right _ _))

end Auxiliary

end QGCT.Catalog
