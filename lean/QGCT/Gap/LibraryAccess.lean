module

public import QGCT.Gap.LibraryMoves

/-!
# Preparing every pool in the generated library
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

theorem Ready.initial (h : Ready U s) : inputs n ⊆ U := h.generated ▸ core_inputs U

theorem Ready.finish (h : Ready U s) {S : Pool n} (hi : inputs n ⊆ S) (hs : S ⊆ U) :
    ∃ c, c ≤ (U \ S).ncard ∧ Run (allowed U) {S} {U} c := by
  by_cases he : U ⊆ S
  · have hh := Set.Subset.antisymm he hs
    exact ⟨0,Nat.zero_le _,hh ▸ .refl _⟩
  obtain ⟨f,hf,hn⟩ := Set.not_subset.mp he
  have hd : Derives ∅ U f := by change f ∈ core U; rwa [h.generated]
  have hc : ¬ ClosedUnder U S := fun hu => hn (hd _ hi (Set.empty_subset _) hu)
  unfold ClosedUnder at hc
  push Not at hc
  obtain ⟨o,v,ho,hv,hne⟩ := hc
  have ht := Set.subset_insert (applyGate o v) S
  have hh : (U \ insert (applyGate o v) S).ncard < (U \ S).ncard :=
    Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset (Set.sdiff_subset_sdiff_right ht)).mpr
      ⟨applyGate o v,⟨ho,hne⟩,fun hx => hx.2 (Set.mem_insert _ _)⟩)
  obtain ⟨c,hl,hr⟩ := h.finish (hi.trans ht) (Set.insert_subset ho hs)
  exact ⟨1+c,by omega,(Run.single _ (gate_in hs o v hv ho)).trans hr⟩
termination_by (U \ S).ncard

theorem Ready.prepare (h : Ready U s) (hs : S ⊆ U) :
    ∃ c, c ≤ U.ncard ∧ Run (allowed U) {∅} {S} c := by
  obtain ⟨c,hc,hr⟩ := h.finish Set.Subset.rfl h.initial
  refine ⟨c,hc.trans (Set.ncard_le_ncard Set.sdiff_subset),?_⟩
  have he := (Run.single _ (seed_in h.initial)).trans
    (hr.trans (Run.single _ (discard_in Set.Subset.rfl hs)))
  simpa [seed,Batch.discard] using he

theorem Ready.access (h : Ready U s) : Access (padded U) ∅ where
  prepare S := by
    obtain ⟨c,_,hr⟩ := h.prepare (show S ∩ U ⊆ U from Set.inter_subset_right)
    exact ⟨c,(include_run hr).trans (Run.single _ (mem_padded.mpr (.inr (.inr ⟨S,rfl⟩))))⟩
  reset S := by
    have he := Run.single _ (mem_padded (U := U) (m := Batch.discard S (S ∩ U)) |>.mpr
      (.inr (.inl ⟨S,rfl⟩)))
    exact he.trans (include_run (Run.single _ (discard_in Set.inter_subset_right
      (Set.empty_subset _))))

theorem Ready.cost_spec (h : Ready U s) (ht : T ⊆ U) (N : ℕ) :
    Run (allowed U) (N • {∅}) (N • {T}) (cost (allowed U) ∅ T N) := by
  obtain ⟨c,_,hc⟩ := h.prepare ht
  exact Nat.sInf_mem (s := {d | Run (allowed U) (N • {∅}) (N • {T}) d}) ⟨N*c,hc.smul N⟩

theorem Ready.cost_eq (h : Ready U s) (ht : T ⊆ U) (N : ℕ) :
    cost (allowed U) ∅ T N = cost (padded U) ∅ T N := by
  have he := project_run (Batch.cost_spec h.access T N)
  have hr : Run (allowed U) (N • {∅}) (N • {T}) (cost (padded U) ∅ T N) := by
    simpa [cut,Multiset.map_nsmul,Set.inter_eq_self_of_subset_left ht] using he
  exact le_antisymm (cost_le hr) (cost_le (include_run (h.cost_spec ht N)))

end QGCT.Gap.Library
