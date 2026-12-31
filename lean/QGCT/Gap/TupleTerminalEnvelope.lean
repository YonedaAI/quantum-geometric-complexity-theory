module

public import QGCT.Gap.TupleTerminalExact

/-!
# A submodular price envelope with free terminal gates

For every current pool take the minimum, over all larger
pools, of their price plus the missing terminal charges. The
minimum retains submodularity and a terminal gate with its
operands available cannot increase it.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Terminal

variable {E U V W : Pool n} {x y z : BooleanFunction n} {a c : ℕ}
  {A B C : Multiset (Pool n)} {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}


variable (p : SubmodPrice n b)

def missing (E S : Pool n) := E.ncard - count E S

theorem account (E S : Pool n) : missing E S + count E S = E.ncard :=
  Nat.sub_add_cancel (Set.ncard_mono Set.inter_subset_left)

theorem missing_mono (E : Pool n) (h : S ⊆ T) : missing E T ≤ missing E S :=
  Nat.sub_le_sub_left (mono E h) _

theorem missing_square (E S T : Pool n) :
    missing E (S ∪ T) + missing E (S ∩ T) = missing E S + missing E T := by
  have := account E S
  have := account E T
  have := account E (S ∪ T)
  have := account E (S ∩ T)
  have := square E S T
  omega

theorem missing_grows (hx : x ∈ E) (hs : x ∉ S) :
    missing E (insert x S) + 1 = missing E S := by
  have := account E (insert x S)
  have := account E S
  have := grows hx hs
  omega

def score (E S : Pool n) := p.value S + b*missing E S

theorem exists_score (E S : Pool n) : ∃ a, ∃ T, S ⊆ T ∧ score p E T = a :=
  ⟨_,S,Set.Subset.rfl,rfl⟩

def envelope (E S : Pool n) := Nat.find (exists_score p E S)

theorem attain (E S : Pool n) : ∃ T, S ⊆ T ∧ score p E T = envelope p E S :=
  Nat.find_spec (exists_score p E S)

theorem upper (E : Pool n) (h : S ⊆ T) : envelope p E S ≤ score p E T :=
  Nat.find_min' (exists_score p E S) ⟨_,h,rfl⟩

theorem increasing (E : Pool n) : Monotone (envelope p E) := by
  intro S T h
  obtain ⟨V,hv,he⟩ := attain p E T
  exact (upper p E (h.trans hv)).trans_eq he

theorem envelope_square (E S T : Pool n) :
    envelope p E (S ∪ T) + envelope p E (S ∩ T) ≤ envelope p E S + envelope p E T := by
  obtain ⟨U,hs,hu⟩ := attain p E S
  obtain ⟨V,ht,hv⟩ := attain p E T
  rw [← hu,← hv]
  apply (Nat.add_le_add (upper p E (Set.union_subset_union hs ht))
    (upper p E (Set.inter_subset_inter hs ht))).trans
  unfold score
  have h := congrArg (b * ·) (missing_square E U V)
  rw [mul_add,mul_add] at h
  have := p.submod U V
  omega

theorem base (E : Pool n) : envelope p E (inputs n) = envelope p E ∅ := by
  apply le_antisymm _ (increasing p E (Set.empty_subset _))
  obtain ⟨U,_,hu⟩ := attain p E ∅
  rw [← hu]
  apply (upper p E (show inputs n ⊆ U ∪ inputs n from Set.subset_union_right)).trans
  apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (missing_mono E Set.subset_union_left))
  simpa only [p.free,add_zero] using Voting.price_union p U (inputs n)

theorem final (h : E ⊆ T) : envelope p E T = p.value T := by
  apply le_antisymm
  · exact (upper p E (Set.Subset.rfl (s:=T))).trans (by simp [score,missing,exact_count h])
  obtain ⟨U,hu,he⟩ := attain p E T
  exact (p.mono hu).trans ((Nat.le_add_right _ _).trans_eq he)

theorem fits (E : Pool n) (hv : ∀ i, v i ∈ S) :
    envelope p E (insert (applyGate o v) S) ≤ envelope p E S + b := by
  obtain ⟨U,hu,he⟩ := attain p E S
  rw [← he]
  apply (upper p E (Set.insert_subset_insert hu)).trans
  unfold score
  have := p.step U o v (fun i => hu (hv i))
  have := Nat.mul_le_mul_left b (missing_mono E (Set.subset_insert (applyGate o v) U))
  omega

theorem waived (hv : ∀ i, v i ∈ S) (hx : applyGate o v ∈ E) :
    envelope p E (insert (applyGate o v) S) ≤ envelope p E S := by
  obtain ⟨U,hu,he⟩ := attain p E S
  rw [← he]
  by_cases hh : applyGate o v ∈ U
  · exact upper p E (Set.insert_subset hh hu)
  apply (upper p E (Set.insert_subset_insert hu)).trans
  have := p.step U o v (fun i => hu (hv i))
  unfold score
  rw [← missing_grows hx hh,mul_add,mul_one]
  omega

end Terminal

end QGCT.Gap.Tuple