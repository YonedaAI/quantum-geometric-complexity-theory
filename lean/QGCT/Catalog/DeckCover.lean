module

public import QGCT.Catalog.DeckFrame

/-!
# Avoiding at most four input positions per requested function

Either the true set meets every subcube specified by four coordinates,
or the false set contains such a subcube. In the second case, leave
its at most four positions out of the active selector positions.
One selector family then works for the entire request.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Deck

variable {I : Type} {A B : Pool m}

variable {n : ℕ}

def Good (F : Frame m I) (f : BooleanFunction m) :=
  Spread F f ∨ Spread F (fun x => !f x)

theorem omissions (hc : n.choose 2 < 2^(m-n)) (f : BooleanFunction m) :
    ∃ U : Finset (Fin m), U.card ≤ 4 ∧
      ∀ e : Fin n ↪ Fin m, (∀ i, e i ∉ U) → Good (frame e hc) f := by
  by_cases hr : Robust f
  · exact ⟨∅,by simp,fun e _ => Or.inl (spread_of_robust e hc hr)⟩
  unfold Robust at hr
  obtain ⟨U,hu⟩ := not_forall.mp hr
  obtain ⟨hs,hn⟩ := not_imp.mp hu
  obtain ⟨w,hw⟩ := not_forall.mp hn
  refine ⟨U,hs,fun e he => Or.inr (spread_of_avoiding e hc (w := w) he ?_)⟩
  intro x hx
  cases h : f x with
  | false => rfl
  | true => exact (hw ⟨x,hx,h⟩).elim

theorem omissions_union {d : ℕ} {F : (Fin n ↪ Fin m) → Frame m I}
    (h : ∀ f : BooleanFunction m, ∃ U : Finset (Fin m), U.card ≤ d ∧
      ∀ e : Fin n ↪ Fin m, (∀ i, e i ∉ U) → Good (F e) f) (T : Finset (BooleanFunction m)) :
    ∃ U : Finset (Fin m), U.card ≤ d * T.card ∧
      ∀ e : Fin n ↪ Fin m, (∀ i, e i ∉ U) → ∀ f ∈ T, Good (F e) f := by
  induction T using Finset.induction_on with
  | empty => exact ⟨∅,by simp,by simp⟩
  | @insert f T hf ih =>
    obtain ⟨U,hU,hu⟩ := ih
    obtain ⟨V,hV,hv⟩ := h f
    refine ⟨V ∪ U,?_,fun e he g hg => ?_⟩
    · rw [Finset.card_insert_of_notMem hf,Nat.mul_add,Nat.mul_one]
      have := Finset.card_union_le V U
      omega
    rcases Finset.mem_insert.mp hg with rfl|ht
    · exact hv e (fun i hi => he i (Finset.mem_union_left _ hi))
    exact hu e (fun i hi => he i (Finset.mem_union_right _ hi)) g ht

theorem avoid {U : Finset (Fin m)} (hn : n + U.card ≤ m) :
    ∃ e : Fin n ↪ Fin m, ∀ i, e i ∉ U := by
  have he : Fintype.card (Fin n) ≤ Fintype.card (↥(Uᶜ)) := by
    rw [Fintype.card_coe,Finset.card_compl,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => Finset.mem_compl.mp (e i).property⟩

theorem frame_for (S : Pool m) (hn : n + 4*S.ncard ≤ m) (hc : n.choose 2 < 2^(m-n)) :
    ∃ F : Frame m (Pair n), Separate F ∧ ∀ f ∈ S, Good F f := by
  obtain ⟨U,hU,hu⟩ := omissions_union (F := fun e => frame e hc) (omissions hc) S.toFinset
  rw [← Set.ncard_eq_toFinset_card'] at hU
  obtain ⟨e,he⟩ := avoid (show n + U.card ≤ m by omega)
  exact ⟨frame e hc,frame_separate e hc,fun f hf => hu e he f (Set.mem_toFinset.mpr hf)⟩

theorem ready_union {A S : Pool m} (ha : Internal A) (hn : ∀ f ∈ S, Next A f) :
    Internal (S ∪ A) := by
  refine ⟨ha.1.trans Set.subset_union_right,fun T ht => ?_⟩
  have hu := ha.2 _ (ht.restrict Set.subset_union_right)
  exact Set.union_subset (fun f hf => ht.step (Or.inl hf) ((hn f hf).mono hu)) hu

/-- The only common wires of distinct resulting programs are the
inputs and requested outputs. -/
structure Independent (S : Pool m) (U : I → Pool m) : Prop where
  full (a : I) : Internal (U a)
  contains (a : I) : S ∪ inputs m ⊆ U a
  shared (a z : I) (hne : a ≠ z) : U a ∩ U z = S ∪ inputs m

theorem libraries [Nontrivial I] (S : Pool m) (F : Frame m I) (he : Separate F)
    (hs : ∀ f ∈ S, Good F f) :
    ∃ U : I → Pool m, Independent S U := by
  choose A hA using library F
  refine ⟨fun a => S ∪ A a,⟨?_,?_,?_⟩⟩
  · exact fun a => ready_union (hA a).2.1 (fun f hf => combine F (hA a).2.2 (hs f hf))
  · exact fun a => Set.union_subset_union Set.Subset.rfl (hA a).2.1.1
  intro a z hne
  rw [← Set.union_inter_distrib_left]
  have he : A a ∩ A z = inputs m := by
    refine Set.Subset.antisymm ?_ (Set.subset_inter (hA a).2.1.1 (hA z).2.1.1)
    rw [← he a z hne]
    exact Set.inter_subset_inter (hA a).1 (hA z).1
  rw [he]

theorem packing (S : Pool m) (hn : n + 4*S.ncard ≤ m)
    (hl : 1 < n.choose 2) (hc : n.choose 2 < 2^(m-n)) :
    ∃ U : Pair n → Pool m, Independent S U := by
  have : Nontrivial (Pair n) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [pair_count]; exact hl)
  obtain ⟨F,he,hF⟩ := frame_for S hn hc
  exact libraries S F he hF

end Deck

end QGCT.Catalog
