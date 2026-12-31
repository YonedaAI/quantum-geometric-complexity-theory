module

public import QGCT.Quantum.DirectedTriples

/-!
# An earliest pivot rules out at most four other variables

At a gate at or before the pivot, any conflicting certificate has a
direct read. After the pivot, the second incoming wire supplies at most
two other candidates. A repeated pivot can be charged at the pivot
itself. The two possible shapes of a certificate each cost at most four.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Triples.Strike

variable {n : ℕ} {C : Circuit signature n 1} {i j : Fin n}
  (T : Strike C i) {g : Fin C.size}

def rivals (g : Fin C.size) : Finset (Fin n) :=
  if g ≤ T.gate then (sources C (.gate g)).erase i
  else ((args C g).erase (.gate T.gate)).biUnion (sources C)

def conflicts : Finset (Fin n) := insert i (T.set.biUnion T.rivals)

lemma raw_bound (hg : g ∈ T.set) (hle : g ≤ T.gate) : (T.rivals g).card ≤ 1 := by
  have hd := ((T.role g hg).resolve_right (fun h => h.1.not_ge hle)).2
  have hi : i ∈ sources C (.gate g) := mem_filter.mpr ⟨mem_univ _,hd⟩
  rw [rivals,ite_eq_left hle,card_erase_of_mem hi]
  have := sources_card C (.gate g)
  omega

lemma bound (hg : g ∈ T.set) : (T.rivals g).card ≤ 2 := by
  by_cases hle : g ≤ T.gate
  · exact (T.raw_bound hg hle).trans (by decide)
  have hd := ((T.role g hg).resolve_left (fun h => hle h.1)).2
  rw [rivals,ite_eq_right hle]
  have h := sum_le_card_nsmul ((args C g).erase (.gate T.gate))
    (fun w => (sources C w).card) 2 (fun w _ => sources_card C w)
  rw [smul_eq_mul, card_erase_of_mem hd] at h
  exact card_biUnion_le.trans (h.trans (by have := card_args C g; omega))

lemma conflicts_card : T.conflicts.card ≤ 5 := by
  let c (g : Fin C.size) := (T.rivals g).card
  have hu (S : Finset (Fin C.size)) (hs : S ⊆ T.set) : ∑ g ∈ S, c g ≤ S.card*2 := by
    simpa only [smul_eq_mul] using sum_le_card_nsmul S c 2 (fun g hg => T.bound (hs hg))
  suffices h : ∑ g ∈ T.set, c g ≤ 4 from
    (card_insert_le _ _).trans (Nat.add_le_add_right (card_biUnion_le.trans h) 1)
  rw [← sum_erase_add _ _ T.main]
  have he : (T.set.erase T.gate).card = 2 := by
    rw [card_erase_of_mem T.main,T.triple.1]
  rcases T.spare with hs | ⟨g,hg,hlt⟩
  · have hz : c T.gate = 0 := by
      unfold c
      rw [rivals,ite_eq_left le_rfl,card_eq_zero]
      apply eq_empty_of_forall_notMem
      intro j hj
      obtain ⟨hne,h⟩ := mem_erase.mp hj
      exact hne (hs j (mem_filter.mp h).2).symm
    have h := hu _ (erase_subset T.gate T.set)
    omega
  · have hge : g ∈ T.set.erase T.gate := mem_erase.mpr ⟨hlt.ne,hg⟩
    rw [← sum_erase_add _ _ hge]
    have h := hu _ ((erase_subset g _).trans (erase_subset T.gate T.set))
    rw [card_erase_of_mem hge,he] at h
    have h₁ : c T.gate ≤ 1 := T.raw_bound T.main le_rfl
    have h₂ : c g ≤ 1 := T.raw_bound hg hlt.le
    omega

lemma raw_conflict (hg : g ∈ T.set) (hj : Wire.input j ∈ args C g) :
    j ∈ T.conflicts := by
  by_cases h : j = i
  · exact mem_insert.mpr (Or.inl h)
  refine mem_insert_of_mem (mem_biUnion.mpr ⟨g,hg,?_⟩)
  rw [rivals]
  split
  · exact mem_erase.mpr ⟨h,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  · exact mem_biUnion.mpr ⟨.input j,mem_erase.mpr ⟨by simp,hj⟩,mem_singleton_self _⟩

lemma collide (R : Strike C j) (hle : T.gate ≤ R.gate)
    (hg : g ∈ T.set) (hg' : g ∈ R.set) : j ∈ T.conflicts := by
  rcases R.role g hg' with h | ⟨hlt,hr⟩
  · exact T.raw_conflict hg h.2
  by_cases h : R.gate = T.gate
  · exact T.raw_conflict T.main (h ▸ R.direct)
  refine mem_insert_of_mem (mem_biUnion.mpr ⟨g,hg,?_⟩)
  rw [rivals,ite_eq_right (hle.trans_lt hlt).not_ge]
  exact mem_biUnion.mpr ⟨.gate R.gate,mem_erase.mpr ⟨fun e => h (Wire.gate.inj e),hr⟩,
    mem_filter.mpr ⟨mem_univ _,R.direct⟩⟩

end QGCT.Quantum.Triples.Strike
