module

public import QGCT.Cuts.Axes

/-!
# Identifying background pools with the same local restrictions
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

def flag (B : Finset (BitString n)) : BooleanFunction n := fun x => decide (x ∈ B)

def ground (H : Finset (BitString n)) : Pool n := inputs n ∪ flag '' {B | B ⊆ H}

theorem free (H : Finset (BitString n)) : inputs n ⊆ ground H := Set.subset_union_left

theorem flag_mem (h : B ⊆ H) : flag B ∈ ground H :=
  Or.inr ⟨B,h,rfl⟩

theorem growth (h : A ⊆ H) : ground A ⊆ ground H := by
  rintro f (hf|⟨B,hb,rfl⟩)
  · exact free H hf
  exact flag_mem ((show B ⊆ A from hb).trans h)

variable (r : Row n) {S T : Pool n}

theorem insert_free (f g : BooleanFunction n) (hg : g ∈ S)
    (he : ∀ y ∈ r.points, f y = g y) : r.value (insert f S) = r.value S := by
  rw [r.agree S he,Set.insert_eq_of_mem hg]

theorem traces (h : ∀ f ∈ S, ∃ g ∈ T, ∀ y ∈ r.points, f y = g y) :
    r.value (S ∪ T) = r.value T := by
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => rw [Set.empty_union]
  | @insert f S _ _ ih =>
    obtain ⟨g,hg,he⟩ := h f (Set.mem_insert _ _)
    rw [Set.insert_union,insert_free r f g (Set.mem_union_right _ hg) he]
    exact ih fun a ha => h _ (Set.mem_insert_of_mem _ ha)

theorem covers (h : ∀ f ∈ S, ∃ g ∈ T, ∀ y ∈ r.points, f y = g y) :
    r.value S ≤ r.value T := (r.mono Set.subset_union_left).trans (traces r h).le

theorem restrict_ground (hr : r.points ⊆ R) (H : Finset (BitString n)) :
    r.value (ground H) = r.value (ground (R ∩ H)) := by
  refine le_antisymm (covers r ?_) (r.mono (growth inter_subset_right))
  rintro f (hf|⟨B,hb,rfl⟩)
  · exact ⟨f,free _ hf,fun _ _ => rfl⟩
  refine ⟨flag (R ∩ B),flag_mem (inter_subset_inter (Subset.refl R) hb),fun y hy => ?_⟩
  simp [flag,hr hy]

theorem full (hr : r.points ⊆ R) : r.value (ground R) = r.value Set.univ := by
  refine le_antisymm (r.mono (Set.subset_univ _)) (covers r ?_)
  intro f _
  refine ⟨flag (R.filter fun y => f y),flag_mem (filter_subset _ _),fun y hy => ?_⟩
  simp [flag,hr hy]

end QGCT.Cuts
