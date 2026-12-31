module

public import QGCT.Gap.TupleSparseAsymptotic

/-!
# Separating the mandatory output gates from the helper work

Give away the first addition of a specified required output
in each pool. Its operands must still be available. Every
ordinary exchange run projects to a run in the discounted
system, saving at least one gate for every output occurrence
present at the end.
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


def count (E U : Pool n) := (E ∩ U).ncard

def bill (E : Pool n) (A : Multiset (Pool n)) := (A.map (count E)).sum

def discount (E : Pool n) (u : Move (Pool n)) :=
  {u with cost := u.cost - (bill E u.give - bill E u.take)}

def free (E : Pool n) := (rules n).image (discount E)

@[simp] theorem single (E S : Pool n) : bill E {S} = count E S := by simp [bill]

@[simp] theorem add (E : Pool n) (A B : Multiset (Pool n)) :
    bill E (A+B) = bill E A + bill E B := by simp [bill]

@[simp] theorem copies (E S : Pool n) (N : ℕ) : bill E (N • {S}) = N * count E S := by
  simp [bill,Multiset.map_nsmul,Multiset.sum_nsmul]

theorem mono (E : Pool n) (h : S ⊆ T) : count E S ≤ count E T :=
  Set.ncard_mono (Set.inter_subset_inter Set.Subset.rfl h)

theorem exact_count (h : E ⊆ S) : count E S = E.ncard := by
  rw [count,Set.inter_eq_self_of_subset_left h]

theorem no_inputs (h : Disjoint E (inputs n)) : count E (inputs n) = 0 := by
  rw [count,Set.disjoint_iff_inter_eq_empty.mp h,Set.ncard_empty]

theorem square (E S T : Pool n) :
    count E (S ∪ T) + count E (S ∩ T) = count E S + count E T := by
  have hh := Set.ncard_union_add_ncard_inter (E ∩ S) (E ∩ T)
  have he : (E ∩ S) ∩ (E ∩ T) = E ∩ (S ∩ T) := by ext; simp; tauto
  rw [he,← Set.inter_union_distrib_left] at hh
  exact hh

theorem grow (E S : Pool n) (x : BooleanFunction n) : count E (insert x S) ≤ count E S + 1 := by
  have hi : E ∩ insert x S ⊆ insert x (E ∩ S) := by
    rintro y ⟨hy,h⟩
    rcases Set.mem_insert_iff.mp h with rfl|h
    · exact Set.mem_insert _ _
    exact Set.mem_insert_of_mem _ ⟨hy,h⟩
  exact (Set.ncard_mono hi).trans (Set.ncard_insert_le _ _)

theorem grows (hx : x ∈ E) (hs : x ∉ S) :
    count E (insert x S) = count E S + 1 := by
  have he : E ∩ insert x S = insert x (E ∩ S) := by ext; simp; grind
  rw [count,he,Set.ncard_insert_of_notMem (fun h : x ∈ E ∩ S => hs h.2)]
  rfl

theorem stable (hx : x ∉ E) (S : Pool n) :
    count E (insert x S) = count E S := by
  have he : E ∩ insert x S = E ∩ S := by ext; simp; grind
  rw [count,he]
  rfl

theorem increment (he : Disjoint E (inputs n)) (u : Move (Pool n)) (hu : u ∈ rules n) :
    bill E u.give ≤ bill E u.take + u.cost := by
  rcases (mem_rules _).mp hu with rfl|⟨S,T,h,rfl⟩|⟨S,T,rfl⟩|⟨S,o,v,_,rfl⟩
  · simp [seed,no_inputs he]
  · simpa only [Batch.discard,single,Nat.add_zero] using mono E h
  · simpa only [exchange,add,single,Nat.add_zero] using (square E S T).le
  exact by simpa only [gate,single] using grow E S (applyGate o v)

theorem release (he : Disjoint E (inputs n)) (h : Run (rules n) A B c) :
    ∃ r, Run (free E) A B r ∧ r + bill E B ≤ c + bill E A := by
  induction h with
  | refl => exact ⟨_,.refl _,le_rfl⟩
  | cons u hu Z _ ih =>
    obtain ⟨r,hr,hh⟩ := ih
    have hm : discount E u ∈ free E := mem_image_of_mem _ hu
    have ht := increment he u hu
    refine ⟨_,Run.cons _ hm Z hr,?_⟩
    rw [add] at hh ⊢
    unfold discount
    dsimp
    omega

end Terminal

end QGCT.Gap.Tuple