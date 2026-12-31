module

public import QGCT.Catalog.UnaryWidth

/-!
# Twelve compulsory discrepancies for a single target

The four-element unary closure of a nonconstant target has exactly
twelve subsets naming one or both signs. A price decrease of five on
the target forces strict decreases on this whole family, regardless
of any assumption of optimality.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Unary

open Sparse

variable {S : Pool m} {f g : BooleanFunction m}

def constants (m : ℕ) : Pool m := {g | Constant g}

/-- Members of the unary closure other than the two signs of f. -/
def spare (f : BooleanFunction m) : Pool m := {g | Constant g ∧ g ≠ f ∧ g ≠ neg f}

def face (f : BooleanFunction m) := Set.powerset (cone f) \ Set.powerset (spare f)

theorem spare_subset (f : BooleanFunction m) : spare f ⊆ cone f := by
  rintro _ ⟨⟨b,rfl⟩,_⟩
  exact cone_constant f b

theorem face_iff (f : BooleanFunction m) (S : Pool m) :
    S ∈ face f ↔ S ⊆ cone f ∧ (f ∈ S ∨ neg f ∈ S) := by
  constructor
  · rintro ⟨hS,hc⟩
    refine ⟨hS,?_⟩
    by_contra hn
    apply hc
    intro g hg
    rcases cone_cases (hS hg) with rfl|rfl|h
    · exact (hn (Or.inl hg)).elim
    · exact (hn (Or.inr hg)).elim
    exact ⟨h,fun he => hn (.inl (he ▸ hg)),fun he => hn (.inr (he ▸ hg))⟩
  rintro ⟨hS,hf|hf⟩
  · exact ⟨hS,fun h => (h hf).2.1 rfl⟩
  exact ⟨hS,fun h => (h hf).2.2 rfl⟩

theorem constants_size (m : ℕ) : (constants m).ncard = 2 := by
  have he : constants m = Set.range (fun b : Bool => fun _ : BitString m => b) := by
    ext f
    simp [constants,Constant]
  rw [he,Set.ncard_range_of_injective]
  · simp [Nat.card_eq_fintype_card]
  exact fun _ _ h => congrFun h (fun _ => false)

theorem cone_eq (f : BooleanFunction m) :
    cone f = insert f (insert (neg f) (constants m)) := by
  apply Set.Subset.antisymm
  · exact fun _ hu => cone_cases hu
  refine Set.insert_subset (cone_self _) (Set.insert_subset (cone_neg _) ?_)
  rintro _ ⟨b,rfl⟩
  exact cone_constant _ _

theorem spare_eq (hf : ¬Constant f) : spare f = constants m := by
  ext g
  exact ⟨fun h => h.1,fun h =>
    ⟨h,fun he => hf (he ▸ h),fun he => hf ((neg_constant f).mp (he ▸ h))⟩⟩

theorem cone_four (hf : ¬Constant f) : (cone f).ncard = 4 := by
  have hn : neg f ∉ constants m := fun h => hf ((neg_constant f).mp h)
  have hu : f ∉ insert (neg f) (constants m) :=
    fun h => Or.elim h (neg_ne f).symm hf
  rw [cone_eq,Set.ncard_insert_of_notMem hu,Set.ncard_insert_of_notMem hn,constants_size]

theorem face_card (hf : ¬ Constant f) : (face f).ncard = 12 := by
  unfold face
  have hs : Set.powerset (spare f) ⊆ Set.powerset (cone f) :=
    fun _ hu => Set.Subset.trans hu (spare_subset _)
  rw [Set.ncard_sdiff hs,Set.ncard_powerset,Set.ncard_powerset,
    cone_four hf,spare_eq hf,constants_size]
  decide

theorem face_le (f : BooleanFunction m) : (face f).ncard ≤ 12 := by
  by_cases hf : Constant f
  · have he : cone f = constants m := by
      rw [cone_eq,Set.insert_eq_of_mem (show neg f ∈ constants m from
        (neg_constant f).mpr hf),Set.insert_eq_of_mem (show f ∈ constants m from hf)]
    apply (Set.ncard_le_ncard (show face f ⊆ Set.powerset (cone f) from Set.sdiff_subset)).trans
    rw [Set.ncard_powerset,he,constants_size]
    decide
  exact (face_card hf).le

theorem face_lower (p : Price m) (hs : S ∈ face f) : p.value {f} ≤ p.value S + 1 := by
  rcases ((face_iff f S).mp hs).2 with h|h
  · exact (p.mono (Set.singleton_subset_iff.mpr h)).trans (Nat.le_succ _)
  have hu : f ∈ cone (neg f) := ⟨Bool.not,neg_neg _⟩
  exact (p.mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))).trans
    (one_step p h hu)

theorem face_upper (q : Price m) (hs : S ∈ face f) : q.value S ≤ q.value {f} + 3 := by
  have hf := cone_self f
  have hh : (↑(cone f \ {f}).toFinset : Pool m) ⊆ cone f := by
    rw [Set.coe_toFinset]
    exact Set.sdiff_subset
  have h := adjoin q f _ hh
  rw [Set.coe_toFinset,Set.insert_sdiff_singleton,Set.insert_eq_of_mem hf,
    ← Set.ncard_eq_toFinset_card',Set.ncard_sdiff (Set.singleton_subset_iff.mpr hf),
    Set.ncard_singleton] at h
  exact (q.mono ((face_iff _ _).mp hs).1).trans (h.trans
    (Nat.add_le_add_left (by have := cone_size f; omega) _))

theorem compulsory {p q : Price m} (h : q.value {f} + 4 < p.value {f}) :
    face f ⊆ differing p q := by
  intro S hs
  have := face_lower p hs
  have := face_upper q hs
  exact (show q.value S < p.value S by omega).ne'

theorem twelve_lower {p q : Price m} (h : q.value {f} + 4 < p.value {f}) :
    12 ≤ (differing p q).ncard := by
  have hn : ¬Constant f := by
    rintro ⟨b,rfl⟩
    have := (p.circuit_bound _).trans (constant_cost (m := m) b)
    omega
  exact (face_card hn).ge.trans (Set.ncard_le_ncard (compulsory h))

end Unary

end QGCT.Catalog
