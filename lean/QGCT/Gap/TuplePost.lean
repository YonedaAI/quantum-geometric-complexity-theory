module

public import QGCT.Gap.TupleRead

/-!
# Reusing the decoder at every batch size

Both the finite exchange cost and the maximal normalized
submodular price pay at most the decoder fee. Auxiliary inputs
may be chosen arbitrarily from the ambient input projections.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


open Slices.Lift (Post ports ports_available)

variable {t : ℕ}

def Budget (d t : ℕ) :=
  ∀ {m : ℕ} {U : Pool m} (a : Fin d → BooleanFunction m) (v : Table m d),
    (∀ i, a i ∈ U) → (∀ y, v y ∈ U) → Synthesis interpretation U {decode a v} t

theorem plain (d : ℕ) : Budget d (fee d) := fun a v ha hv => tree a v ha hv

theorem Budget.mono (h : Budget d t) (hk : t ≤ k) : Budget d k :=
  fun a v ha hv => (h a v ha hv).mono Set.Subset.rfl Set.Subset.rfl hk

theorem post (h : Budget d t) (a : Fin d → BooleanFunction n) (v : Table n d)
    (ha : ∀ i, a i ∈ S) (hv : ∀ y, v y ∈ S) :
    Post S (decode a v) t := by
  let read (w : S) : BooleanFunction (Fintype.card S) := fun x => x (Fintype.equivFin S w)
  have hi (w : S) : read w ∈ inputs _ := ⟨_,rfl⟩
  let addr := fun i => read ⟨a i,ha i⟩
  let data := fun y => read ⟨v y,hv y⟩
  refine ⟨decode addr data,?_,h _ _ (fun i => hi _) (fun y => hi _)⟩
  funext x
  simp [decode,addr,data,read,ports]

theorem relative (h : S ⊆ inputs n ∪ T) :
    maximumPrice S ≤ maximumPrice T := by
  obtain ⟨b,hb,p,hp⟩ := maximumPrice_attained S
  rw [← hp]
  apply le_trans _ (price_le_maximum p hb T)
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hu := (p.mono h).trans (Voting.price_union p (inputs n) T)
  rw [p.free,zero_add] at hu
  exact_mod_cast hu

theorem post_price {f : BooleanFunction n} (h : Post S f k) :
    maximumPrice {f} ≤ maximumPrice S + k := by
  obtain ⟨u,rfl,hu⟩ := h
  exact (Voting.maximum_singleton _ _).trans
    (add_le_add (relative ((ports_available S).trans Set.subset_union_right))
      ((Voting.maximum_complexity u).trans (Nat.cast_le.mpr hu.complexity_le)))

theorem post_batch {f : BooleanFunction n} (h : Post S f k) (N : ℕ) :
    batchCost {f} N ≤ batchCost S N + N*k := by
  obtain ⟨u,rfl,hu⟩ := h
  exact (Voting.batch_singleton _ _ _).trans
    (Nat.add_le_add (Slices.Lift.batch_mono (ports_available S) _)
      ((batchCost_upper _ _).trans (Nat.mul_le_mul_left _ (cost_from_inputs hu))))

def readout (addr : Fin d → Fin m) (data : Fin n → Fin m) (v : Table n d) :
    BooleanFunction m :=
  fun x => v (x ∘ addr) (x ∘ data)

theorem readout_post (h : Budget d t) (addr : Fin d → Fin m) (data : Fin n → Fin m) (v : Table n d) :
    Post (inputs m ∪ (fun f => f ∘ (fun x => x ∘ data)) '' Set.range v)
      (readout addr data v) t :=
  post h (fun i x => x (addr i)) (fun j x => v j (x ∘ data))
    (fun i => Or.inl ⟨addr i,rfl⟩) (fun j => Or.inr ⟨v j,⟨j,rfl⟩,rfl⟩)

theorem projections (data : Fin n → Fin m) :
    Voting.coordinates (fun x : BitString m => x ∘ data) ⊆ inputs m := by
  rintro _ ⟨i,rfl⟩
  exact ⟨data i,rfl⟩

theorem readout_price (h : Budget d t) (addr : Fin d → Fin m) (data : Fin n → Fin m) (v : Table n d) :
    maximumPrice {readout addr data v} ≤ maximumPrice (Set.range v) + t := by
  apply (post_price (readout_post h addr data v)).trans
  apply add_le_add_left
  apply (relative Set.Subset.rfl).trans
  apply (Voting.maximum_substitution (fun x : BitString m => x ∘ data) _).trans
  have hp := Voting.maximum_cost (Voting.coordinates (fun x : BitString m => x ∘ data))
  rw [← batchCost_one,batch_inputs (projections data),Nat.cast_zero] at hp
  exact add_le_of_nonpos_left hp

theorem readout_batch (h : Budget d t) (addr : Fin d → Fin m) (data : Fin n → Fin m)
    (v : Table n d) (N : ℕ) :
    batchCost {readout addr data v} N ≤ batchCost (Set.range v) N + N*t := by
  apply (post_batch (readout_post h addr data v) N).trans
  apply Nat.add_le_add_right
  apply (batch_relative Set.Subset.rfl N).trans
  apply (Voting.batch_substitution (fun x : BitString m => x ∘ data) _ _).trans
  rw [batch_inputs (projections data),zero_add]

theorem readout_cost (h : Budget d t) (addr : Fin d → Fin m) (data : Fin n → Fin m) (v : Table n d) :
    complexity interpretation (single (readout addr data v)) ≤ poolCost (Set.range v) + t := by
  simpa only [batchCost_one,Slices.Lift.cost_single,one_mul] using readout_batch h addr data v 1

end QGCT.Gap.Tuple
