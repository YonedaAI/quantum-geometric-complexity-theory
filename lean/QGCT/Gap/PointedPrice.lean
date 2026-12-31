module

public import QGCT.Gap.PointedGates

/-!
# A joint lower bound for a family of changing outputs

Each distinct marked output contributes one unit in addition to
the number of visible coordinates witnessed at the common row.
The price works under arbitrary sharing and at every batch size.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Pointed

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Slices.Support (Uses)

variable {H : Set (Fin n)} {x : BitString n} {a : Bool} {i j : Fin n}

def units (H : Set (Fin n)) (x : BitString n) (a : Bool) (S : Pool n) :=
  (covered H x a S).card + (marked H x a S).card

def price (H : Set (Fin n)) (x : BitString n) (a : Bool) : SubmodPrice n 1 where
  value := units H x a
  mono _ _ hs := Nat.add_le_add (card_le_card (covered_mono H x a hs))
    (card_le_card (marked_mono H x a hs))
  free := by simp only [units,covered_inputs,marked_inputs,card_empty,zero_add]
  submod S T := by
    unfold units
    linarith only [covered_square H x a S T,marked_square H x a S T]
  step S o v hv := by
    have h₁ := gate H x a S o v hv
    have h₂ := marked_step (H:=H) (x:=x) (a:=a) S (applyGate o v)
    unfold Budget at h₁
    unfold units
    omega

theorem all_price (H : Set (Fin n)) (x : BitString n) (a : Bool) (S : Pool n) :
    (units H x a S:ℝ) ≤ maximumPrice S := by
  simpa only [price,Nat.cast_one,div_one] using price_le_maximum (price H x a) Nat.one_pos S

theorem all_batches (H : Set (Fin n)) (x : BitString n) (a : Bool) (S : Pool n) (N : ℕ) :
    N*units H x a S ≤ batchCost S N := by
  simpa only [price,mul_one] using price_le_batch (price H x a) Nat.one_pos S N

theorem all_runs {Z : Multiset (Pool n)} (H : Set (Fin n)) (x : BitString n) (a : Bool)
    (hr : Run (rules n) (Z + N • {∅}) (Z + N • {S}) c) : N*units H x a S ≤ c := by
  have hh := hr.reserve_bound (score_feasible (price H x a) Nat.one_pos)
  rw [score_empty,sub_zero,score,Nat.cast_one,div_one] at hh
  exact_mod_cast hh

theorem marked_all (h : ∀ f ∈ S, Mark H x a f) : (marked H x a S).card = Nat.card S := by
  have he : marked H x a S = S.toFinset := by
    ext f
    rw [mem_marked,Set.mem_toFinset]
    exact ⟨And.left,fun hf => ⟨hf,h f hf⟩⟩
  rw [he,Nat.card_coe_set_eq,Set.ncard_eq_toFinset_card']

structure Family (H : Set (Fin n)) (x : BitString n) (a : Bool) (S : Pool n)
    (I : Finset (Fin n)) : Prop where
  distinct : ∀ f ∈ S, Mark H x a f
  witnesses : ∀ i ∈ I, ∃ f ∈ S, Hits H x a f i

variable {I : Finset (Fin n)}

namespace Family

variable (h : Family H x a S I)

include h

theorem units_lower : I.card + Nat.card S ≤ units H x a S := by
  rw [units,marked_all h.distinct]
  apply Nat.add_le_add_right
  apply card_le_card
  intro i hi
  obtain ⟨f,hf,he⟩ := h.witnesses i hi
  exact first hf (Or.inl (h.distinct f hf).1) he

theorem maximum : ((I.card + Nat.card S:ℕ):ℝ) ≤ maximumPrice S :=
  (Nat.cast_le.mpr h.units_lower).trans (all_price H x a S)

theorem batch (N : ℕ) : N*(I.card+Nat.card S) ≤ batchCost S N :=
  (Nat.mul_le_mul_left N h.units_lower).trans (all_batches H x a S N)

theorem circuit : I.card+Nat.card S ≤ poolCost S := by
  simpa only [batchCost_one,one_mul] using h.batch 1

theorem reserve {Z : Multiset (Pool n)}
    (hr : Run (rules n) (Z + N • {∅}) (Z + N • {S}) c) :
    N*(I.card+Nat.card S) ≤ c :=
  (Nat.mul_le_mul_left N h.units_lower).trans (all_runs H x a hr)

end Family

end QGCT.Gap.Library.Pointed
