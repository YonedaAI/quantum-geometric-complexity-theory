module

public import QGCT.Gap.TupleTerminalPrice

/-!
# Closing a pool under the required outputs

Start at any paid prefix and repeatedly use enabled terminal
gates. Stop when no further terminal can be obtained at zero
cost. If the old budget is insufficient then this gives a
closed obstruction missing some required output.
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


def Closed (E S : Pool n) :=
  inputs n ⊆ S ∧ ∀ o (v : Fin (signature.Arity o) → BooleanFunction n),
    (∀ i, v i ∈ S) → applyGate o v ∈ E → applyGate o v ∈ S

def Reached (E S : Pool n) (a : ℕ) :=
  ∃ c ≤ a, Run (free E) {∅} {S} c

theorem lifted (E : Pool n) {u : Move (Pool n)} (h : u ∈ rules n) :
    Run (free E) u.take u.give (discount E u).cost := Run.single _ (mem_image_of_mem _ h)

theorem root (E : Pool n) : Reached E (inputs n) 0 := by
  have hh := lifted E ((mem_rules (seed n)).mpr (Or.inl rfl))
  exact ⟨_,by simp [discount,seed],hh⟩

theorem Reached.keep (h : Reached E S a) (ht : T ⊆ S) : Reached E T a := by
  obtain ⟨c,hc,hr⟩ := h
  have hh := lifted E ((mem_rules _).mpr (Or.inr (Or.inl ⟨S,T,ht,rfl⟩)))
  exact ⟨_,by simpa [discount,Batch.discard] using hc,hr.trans hh⟩

theorem lifted_gate (E : Pool n) (hv : ∀ i, v i ∈ S) :
    Run (free E) {S} {insert (applyGate o v) S} (discount E (gate S o v)).cost :=
  lifted E ((mem_rules _).mpr (Or.inr (Or.inr (Or.inr ⟨S,o,v,hv,rfl⟩))))

theorem Reached.extra (h : Reached E S a) (hv : ∀ i, v i ∈ S) :
    Reached E (insert (applyGate o v) S) (a+1) := by
  obtain ⟨c,hc,hr⟩ := h
  exact ⟨_,Nat.add_le_add hc (Nat.sub_le _ _),hr.trans (lifted_gate E hv)⟩

theorem Reached.issue (h : Reached E S a) (hv : ∀ i, v i ∈ S) (hx : applyGate o v ∈ E) :
    Reached E (insert (applyGate o v) S) a := by
  by_cases he : applyGate o v ∈ S
  · rwa [Set.insert_eq_of_mem he]
  obtain ⟨c,hc,hr⟩ := h
  have hh : (discount E (gate S o v)).cost = 0 := by
    simp only [discount,gate,single,grows hx he]
    omega
  exact ⟨_,by simpa only [hh,Nat.add_zero] using hc,hr.trans (lifted_gate E hv)⟩

theorem Reached.close (h : Reached E S a) (hs : inputs n ⊆ S) :
    ∃ T, Closed E T ∧ Reached E T a ∧ S ⊆ T ∧ T ⊆ E ∪ S := by
  let A := univ.filter fun T : Pool n => Reached E T a ∧ S ⊆ T ∧ T ⊆ E ∪ S
  have hi : S ∈ A := mem_filter.mpr ⟨mem_univ _,h,Set.Subset.rfl,Set.subset_union_right⟩
  obtain ⟨T,ht,hm⟩ := A.exists_max_image Set.ncard ⟨S,hi⟩
  obtain ⟨hr,h₁,h₂⟩ := (mem_filter.mp ht).2
  refine ⟨T,⟨hs.trans h₁,?_⟩,hr,h₁,h₂⟩
  intro o v hv hx
  by_contra hn
  have hu : insert (applyGate o v) T ∈ A :=
    mem_filter.mpr ⟨mem_univ _,hr.issue hv hx,h₁.trans (Set.subset_insert _ _),
      Set.insert_subset (Or.inl hx) h₂⟩
  have := hm _ hu
  rw [Set.ncard_insert_of_notMem hn] at this
  omega

theorem Reached.finish (h : Reached E S a) (he : Disjoint E (inputs n)) (ht : E ⊆ S) :
    poolCost E ≤ a + E.ncard := by
  obtain ⟨c,hc,hr⟩ := h.keep ht
  exact (exact_single he Set.Subset.rfl a).mpr ⟨_,hc,by simpa [Helpers] using hr⟩

theorem initial (E : Pool n) :
    ∃ S, Closed E S ∧ Reached E S 0 ∧ S.ncard ≤ E.ncard+n := by
  obtain ⟨S,h,h₀,_,hs⟩ := (root E).close Set.Subset.rfl
  refine ⟨S,h,h₀,(Set.ncard_mono hs).trans ((Set.ncard_union_le _ _).trans ?_)⟩
  apply Nat.add_le_add_left
  unfold inputs
  rw [← Set.image_univ]
  apply le_trans Set.ncard_image_le
  simp

end Terminal

end QGCT.Gap.Tuple