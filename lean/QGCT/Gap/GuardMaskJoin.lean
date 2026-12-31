module

public import QGCT.Gap.GuardMaskLower

/-!
# Combining arbitrary outputs with one XOR or XNOR

Shared batch costs add with at most four extra ordinary
gates per copy of the result. This is also a comparison
against the price of a reference on precisely the same
input space.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



variable {u v : Wire n}

def joint (u v : Wire n) (s : BitString n) : BitString 2 :=
  fun i => if i.val = 0 then u s else v s

def test (b : Bool) : Wire 2 := balancedLift (Xor.orient b (source (0 : Fin 1)))

theorem four (b : Bool) : poolCost {test b} = 4 := by
  cases b with
  | false => rw [test,Xor.orient_zero,Xor.sharp_upper,Xor.source_cost]
  | true =>
    rw [test,show ∀ f : Wire 1, Xor.orient true f = Bool.not ∘ f from
      fun f => by funext x; simp [Xor.orient],Xor.sharp_lower,Xor.neg_source_cost]

theorem joint_coord (u v : Wire n) : Voting.coordinates (joint u v) ⊆ {u} ∪ {v} := by
  rintro _ ⟨i,rfl⟩
  by_cases h : i.val = 0
  · exact Or.inl (by simp [joint,h])
  exact Or.inr (by simp [joint,h])

theorem joint_cost (u v : Wire n) (N : ℕ) :
    batchCost (Voting.coordinates (joint u v)) N ≤ batchCost {u} N + batchCost {v} N :=
  (Lift.batch_mono (joint_coord _ _) _).trans (Voting.batch_union _ _ _)

theorem merge_batch (u v : Wire n) (N : ℕ) (b : Bool) :
    batchCost {fun s => u s ^^ (b ^^ v s)} N ≤ batchCost {u} N + batchCost {v} N + N*4 := by
  have he : (fun s => u s ^^ (b ^^ v s)) = test b ∘ joint u v := rfl
  rw [he]
  exact (Voting.batch_singleton _ _ _).trans
    (Nat.add_le_add (joint_cost _ _ _) ((batchCost_upper _ _).trans (by rw [four])))

theorem merge_price (u v : Wire n) (b : Bool) :
    maximumPrice {fun s => u s ^^ (b ^^ v s)} ≤ maximumPrice {u} + maximumPrice {v} + 4 := by
  have h : maximumPrice (Voting.coordinates (joint u v)) ≤ maximumPrice {u} + maximumPrice {v} := by
    obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained (Voting.coordinates (joint u v))
    rw [← hp]
    apply le_trans _ (add_le_add (price_le_maximum p hb {u}) (price_le_maximum p hb {v}))
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (p.mono (joint_coord u v)).trans (Voting.price_union p _ _))
      (Nat.cast_nonneg _)
  have he : (fun s => u s ^^ (b ^^ v s)) = test b ∘ joint u v := rfl
  rw [he]
  apply (Voting.maximum_singleton _ _).trans
  exact add_le_add h ((Voting.maximum_cost _).trans (by rw [four]; norm_num))

theorem Free.price {X : BitString k → BitString r} (hX : Free X) (g : Wire r) :
    maximumPrice {g ∘ X} ≤ maximumPrice {g} := by
  apply (Voting.maximum_singleton _ _).trans
  have hh := Voting.maximum_cost (Voting.coordinates X)
  rw [←batchCost_one,Lift.batch_inputs hX.coordinates] at hh
  simpa using add_le_add_left hh (maximumPrice {g})

theorem batch (h : Wire n) (g : Wire r) (m N : ℕ) :
    batchCost {combine h g m} N + m*(N/2) ≤
      batchCost {h} N + batchCost {g} N + N*(11*m+4) := by
  have hb := merge_batch (h ∘ control n r m) (chain g m ∘ payload n r m) N false
  rw [show (fun s => (h ∘ control n r m) s ^^ (false ^^ (chain g m ∘ payload n r m) s)) =
    combine h g m by funext s; simp [combine]] at hb
  have := (control_free n r m).batch h N
  have := (payload_free n r m).batch (chain g m) N
  have := chain_batch g m N
  rw [Nat.mul_add]
  omega

theorem price (h : Wire n) (g : Wire r) (m : ℕ) :
    maximumPrice {combine h g m} + m/2 ≤
      maximumPrice {h} + maximumPrice {g} + (11*m+4:ℕ) := by
  have hb := merge_price (h ∘ control n r m) (chain g m ∘ payload n r m) false
  rw [show (fun s => (h ∘ control n r m) s ^^ (false ^^ (chain g m ∘ payload n r m) s)) =
    combine h g m by funext s; simp [combine]] at hb
  push_cast
  linarith only [hb,(control_free n r m).price h,(payload_free n r m).price (chain g m),chain_price g m]

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
