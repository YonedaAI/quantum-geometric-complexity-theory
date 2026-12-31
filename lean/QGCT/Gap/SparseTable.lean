module

public import QGCT.Gap.ZoneIntegral

/-!
# Sparse integral certificates independent of any prior guard

List only states without free inputs. The value at a missing
state is the top label. Local comparisons, exchanges and gate
checks on the listed states suffice for global legality. Neither
the origin of the chosen list nor a global price witnessing its
size enters the soundness statement.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Sparse

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Round (budget level)
open Balance (paid Tables mem_paid)
open Zone (Label)

variable {D : Set (Pool n)} {w : D → Label b k}

def erase (S : Pool n) : Pool n := paid S

theorem mem_erase : f ∈ erase S ↔ f ∈ S ∧ f ∉ inputs n := mem_paid _ _

theorem erase_subset (S : Pool n) : erase S ⊆ S := fun _ hf => (mem_erase.mp hf).1

theorem erase_mono : Monotone (erase (n := n)) :=
  fun _ _ he => coe_subset.mpr (Balance.paid_mono he)

@[simp] theorem erase_idem (S : Pool n) : erase (erase S) = erase S := by
  ext f
  simp only [mem_erase]
  tauto

@[simp] theorem erase_inputs (n : ℕ) : erase (inputs n) = ∅ := by simp [erase,Balance.paid_inputs]

@[simp] theorem erase_empty : erase (∅ : Pool n) = ∅ := by
  ext f
  simp [mem_erase]

theorem erase_union (S T : Pool n) : erase (S ∪ T) = erase S ∪ erase T := by
  simp [erase,Balance.paid_union]

theorem erase_inter (S T : Pool n) : erase (S ∩ T) = erase S ∩ erase T := by
  simp [erase,Balance.paid_inter]

theorem erase_insert (S : Pool n) (f : BooleanFunction n) :
    erase (insert f (erase S)) = erase (insert f S) := by
  ext g
  simp only [mem_erase,Set.mem_insert_iff]
  tauto

theorem erase_cover (S : Pool n) : S ⊆ erase S ∪ inputs n := by
  intro f hf
  by_cases he : f ∈ inputs n
  · exact Or.inr he
  exact Or.inl (mem_erase.mpr ⟨hf,he⟩)

def evaluate (w : D → Label b k) (S : Pool n) :=
  if h : erase S ∈ D then (w ⟨erase S,h⟩).val else level b k

theorem outside (he : erase S ∉ D) : evaluate w S = level b k := dite_eq_right he

theorem cap (w : D → Label b k) (S : Pool n) : evaluate w S ≤ level b k := by
  unfold evaluate
  split
  · exact Nat.le_of_lt_succ (Fin.isLt _)
  · exact le_rfl

@[simp] theorem same (w : D → Label b k) (S : Pool n) : evaluate w (erase S) = evaluate w S := by
  simp [evaluate]

structure Valid (w : D → Label b k) : Prop where
  free : evaluate w ∅ = 0
  monotone : ∀ S ∈ D, ∀ T ⊆ S, evaluate w T ≤ evaluate w S
  square : ∀ S ∈ D, ∀ T ∈ D, evaluate w (S ∪ T) + evaluate w (S ∩ T) ≤
    evaluate w S + evaluate w T
  gate : ∀ S ∈ D, ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
    (∀ i, v i ∈ S ∪ inputs n) →
    evaluate w (insert (applyGate o v) S) ≤ evaluate w S + budget b k

namespace Valid

variable (h : Valid w)

include h

theorem mono : Monotone (evaluate w) := by
  intro S T he
  by_cases ht : erase T ∈ D
  · simpa only [same] using h.monotone _ ht _ (erase_mono he)
  rw [outside ht]
  exact cap _ _

theorem submod (S T : Pool n) : evaluate w (S ∪ T) + evaluate w (S ∩ T) ≤
    evaluate w S + evaluate w T := by
  by_cases hs : erase S ∈ D
  · by_cases ht : erase T ∈ D
    · simpa only [← erase_union,← erase_inter,same] using h.square _ hs _ ht
    rw [outside ht,add_comm _ (level b k)]
    exact Nat.add_le_add (cap _ _) (h.mono Set.inter_subset_left)
  rw [outside hs]
  exact Nat.add_le_add (cap _ _) (h.mono Set.inter_subset_right)

theorem step (S : Pool n) (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n)
    (hv : ∀ i, v i ∈ S) :
    evaluate w (insert (applyGate o v) S) ≤ evaluate w S + budget b k := by
  by_cases hs : erase S ∈ D
  · have he := h.gate _ hs o v (fun i => erase_cover S (hv i))
    rw [← same _ (insert _ _),erase_insert,same,same] at he
    exact he
  rw [outside hs]
  exact (cap _ _).trans (Nat.le_add_right _ _)

def price (h : Valid w) : SubmodPrice n (budget b k) where
  value := evaluate w
  mono := h.mono
  free := by rw [← same _ (inputs n),erase_inputs]; exact h.free
  submod := h.submod
  step := h.step

end Valid

end QGCT.Gap.Library.Sparse
