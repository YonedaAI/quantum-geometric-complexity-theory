module

public import QGCT.Gap.TupleSquareEligible

/-!
# Certifying all possible gates using a pair in either order
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


theorem two (hx : x ∈ H ∩ S) (hy : y ∈ H ∩ S) (hn : x ≠ y)
    (ha : f (x,some y) = z) (hb : f (y,some x) = z) :
    ∃ a ∈ pairs H S, ∃ b ∈ pairs H S, a ≠ b ∧ f a = z ∧ f b = z :=
  ⟨_,⟨hx,Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hy)⟩,
   _,⟨hy,Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hx)⟩,
   fun h => hn (congrArg Prod.fst h),ha,hb⟩

theorem Eligible.certifies (h : Eligible E H) : Certifies E H (output E) := by
  intro S o v hv ht hn
  have hu (i) : applyGate o v ≠ v i := fun he => hn (he.symm ▸ hv i)
  cases o with
  | const b =>
    obtain ⟨t,he⟩ := h.varies _ ht (!b)
    change b = !b at he
    cases b <;> contradiction
  | not =>
    have hi : v 0 ∈ H ∩ S := ⟨h.inverse ht (hu 0),hv 0⟩
    refine ⟨(v 0,none),⟨hi,Set.mem_insert _ _⟩,(v 0,some (v 0)),
      ⟨hi,Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ hi)⟩,by simp,rfl,?_⟩
    change _ = invert (v 0)
    simp [output]
  | and =>
    change meet (v 0) (v 1) ∈ E at ht
    have hh := (meet_swap _ _ ▸ ht : meet (v 1) (v 0) ∈ E)
    have hx : v 0 ∈ H ∩ S := ⟨h.meet_left ht (hu 0),hv 0⟩
    have hy : v 1 ∈ H ∩ S :=
      ⟨h.meet_left hh (fun he => hu 1 ((meet_swap _ _).trans he)),hv 1⟩
    have he : v 0 ≠ v 1 := by
      intro he
      apply hu 0
      change meet (v 0) (v 1) = v 0
      rw [← he]
      exact funext fun _ => Bool.and_self _
    exact two hx hy he (Eligible.hitMeet he ht)
      ((Eligible.hitMeet he.symm hh).trans (meet_swap _ _))
  | or =>
    change join (v 0) (v 1) ∈ E at ht
    have hh := (join_swap _ _ ▸ ht : join (v 1) (v 0) ∈ E)
    have hx : v 0 ∈ H ∩ S := ⟨h.join_left ht (hu 0),hv 0⟩
    have hy : v 1 ∈ H ∩ S :=
      ⟨h.join_left hh (fun he => hu 1 ((join_swap _ _).trans he)),hv 1⟩
    have he : v 0 ≠ v 1 := by
      intro he
      apply hu 0
      change join (v 0) (v 1) = v 0
      rw [← he]
      exact funext fun _ => Bool.or_self _
    exact two hx hy he (h.hitJoin he ht)
      ((h.hitJoin he.symm hh).trans (join_swap _ _))

theorem Eligible.bound (h : Eligible E H) (he : Disjoint E (inputs n))
    (hi : tally H (inputs n) ≤ k) (r : ℕ) :
    (E.ncard:ℝ) + (min (r^2) (2*E.ncard) : ℕ) / (2*r+1:ℝ) ≤ maximumPrice E + k :=
  Square.bound he h.separated h.certifies hi r

end Square

end QGCT.Gap.Tuple