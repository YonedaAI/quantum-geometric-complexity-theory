module

public import QGCT.Quantum.BranchPlan

/-!
# Maximal simultaneous savings at price four
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {z : BitString n} {h v : Fin C.size} {Y Z H : Finset (Fin C.size)}
    {U : Finset (Fin C.size)} {X' : Finset (Fin n)} {W W' Y' Z' H' : Finset (Fin C.size)}
    {z' : BitString n}

open scoped Classical

/-- No further disjoint plan has positive value. -/
def exhausted (D : Frame C A π) (P : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop :=
  ∀ X' Y' Z' H' W' z', D.Plan P X' Y' Z' H' W' z' → Disjoint X X' →
    Disjoint Y (Y' ∪ W') → H' ∪ W' = ∅

lemma exhausted.full (a : D.exhausted P X Y) : D.full P X Y := by
  intro X' Y' Z' H' z' h hx hy hc
  simpa using a _ _ _ _ _ _ (h.plan hc) hx (by simpa)

theorem maximal_plan (D : Frame C A π) (P : ℕ) :
    ∃ X Y Z H W z, D.Plan P X Y Z H W z ∧ D.exhausted P X (Y ∪ W) := by
  let F := D.mass.powerset.filter fun U => ∃ X Y Z H W z, D.Plan P X Y Z H W z ∧ U = H ∪ W
  have mem {X Y Z H W z} (h : D.Plan P X Y Z H W z) : H ∪ W ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (union_subset (h.paid.trans h.charged) h.extra),
      X,Y,Z,H,W,z,h,rfl⟩
  have empty : D.Plan P ∅ ∅ ∅ ∅ ∅ D.z := by constructor <;> simp
  obtain ⟨U,hU,ht⟩ := exists_max_image F Finset.card ⟨_,mem empty⟩
  obtain ⟨X,Y,Z,H,W,z,h,rfl⟩ := (mem_filter.mp hU).2
  refine ⟨X,Y,Z,H,W,z,h,?_⟩
  intro X' Y' Z' H' W' z' h' hx hd
  obtain ⟨v,hv⟩ := h.combine h' hd hx
  have hc := ht _ (mem hv)
  have ha : Disjoint (H ∪ W) (H' ∪ W') :=
    hd.mono (union_subset_union h.paid le_rfl) (union_subset_union h'.paid le_rfl)
  rw [show H ∪ H' ∪ (W ∪ W') = H ∪ W ∪ (H' ∪ W') by ac_rfl,
    card_union_of_disjoint ha] at hc
  exact card_eq_zero.mp (by omega)

end QGCT.Quantum.Residual.Frame
