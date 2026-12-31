module

public import QGCT.Quantum.BranchShared

/-!
# Excluding one maximum packing restores independence
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {z : BitString n} {g h q v : Fin C.size} {w : Wire n C.size}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {U V : Finset (Fin C.size)}
    {r s : Fin C.size}

open scoped Classical

lemma exhausted.mono (a : D.exhausted P X Y) (hx : X ⊆ S) (hy : Y ⊆ U) :
    D.exhausted P S U :=
  fun _ _ _ _ _ _ h hs hu => a _ _ _ _ _ _ h (hs.mono_left hx) (hu.mono_left hy)

theorem exhausted.choose (a : D.exhausted P X Y) (ho : D.standard) (ha : D.aligned)
    (hp : D.Bound P) (ht : D.SwapTest k) :
    ∃ S T U V z, D.Cluster k P S T U V z ∧
      D.exhausted P (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)) ∧
      D.independent k (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)) := by
  let F := D.active.powerset.filter fun S => ∃ T U V z, D.Cluster k P S T U V z
  have mem {S T U V z} (h : D.Cluster k P S T U V z) : S ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr h.active,T,U,V,z,h⟩
  have empty : D.Cluster k P ∅ ∅ ∅ ∅ D.z := by constructor <;> simp [Shelter]
  obtain ⟨S,hS,hmax⟩ := exists_max_image F Finset.card ⟨_,mem empty⟩
  obtain ⟨T,U,V,z,h⟩ := (mem_filter.mp hS).2
  have he : D.exhausted P (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)) :=
    a.mono subset_union_left subset_union_left
  refine ⟨S,T,U,V,z,h,he,?_⟩
  intro i j g r s hi hj hr hs
  by_contra hn
  have h₀ : D.Rules P (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)) := ⟨ho,ha,hp,he.full⟩
  obtain ⟨q,w,hw,hd⟩ := h₀.share ht hi hj hn hr hs
  have hi' := (notMem_union.mp (unassigned hi)).2
  have hj' := (notMem_union.mp (unassigned hj)).2
  obtain ⟨v,hv⟩ := h.combine hw (disjoint_union_right.mpr
    ⟨disjoint_singleton_right.mpr hi',disjoint_singleton_right.mpr hj'⟩)
    (hd.mono_left subset_union_right)
  have h₁ := hmax _ (mem hv)
  have h₂ := (notMem_union.mp hi').1
  rw [card_union_of_disjoint (disjoint_singleton_right.mpr h₂),card_singleton] at h₁
  omega

lemma Cluster.pressure (a : D.Cluster k P S T U V z) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :
    D.pressure (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)) ≤ D.pressure X Y + 6*T.card := by
  have := card_union_le X (S ∪ T)
  have := card_union_le Y (U ∪ V)
  have := card_union_le S T
  have := card_union_le U V
  have := a.paired
  have := a.cost
  have := a.reserve
  unfold Frame.pressure
  omega

end QGCT.Quantum.Residual.Frame
