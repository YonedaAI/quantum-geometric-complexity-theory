module

public import QGCT.Quantum.RidgeFamily
public import QGCT.Quantum.CrestReserve

/-!
# Maximal simultaneous screens and their exclusions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {h q u v : Fin C.size} {p : Wire n C.size}
    {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {d : ℕ} {f : Form (Wire n C.size)}
    {U L : Finset (Fin C.size)} {X' : Finset (Fin n)} {t : Fin C.size}
    {Y' : Finset (Fin C.size)}

open scoped Classical

variable {μ : Fin n → Fin n} {φ : Fin n → Fin C.size}

/-- No remaining pair admits simultaneous screening at a charged site. -/
def NoInterlock (D : Frame C A π) (k : ℕ) (X : Finset (Fin n)) (Y : Finset (Fin C.size)) :=
  ∀ ⦃i j v⦄, i ∉ X → j ∉ X → v ∉ Y → D.Interlock k 9 i j v → False

lemma NoInterlock.mono (h : D.NoInterlock k X Y) (hx : X ⊆ S) (hy : Y ⊆ U) :
    D.NoInterlock k S U := fun _ _ _ hi hj hv => h (mt (@hx _) hi) (mt (@hx _) hj) (mt (@hy _) hv)

private lemma inject_update {I J : Type} [DecidableEq I] [DecidableEq J] {T : Finset I}
    {u : I} {v : J} {f : I → J} (h : Set.InjOn f T) (hv : v ∉ T.image f) :
    Set.InjOn (Function.update f u v) ↑(insert u T) := by
  intro p hp q hq he
  change p ∈ insert u T at hp
  change q ∈ insert u T at hq
  by_cases h₁ : p = u
  · by_cases h₂ : q = u
    · exact h₁.trans h₂.symm
    rw [h₁,Function.update_self,Function.update_of_ne h₂] at he
    exact (hv (mem_image.mpr ⟨q,(mem_insert.mp hq).resolve_left h₂,he.symm⟩)).elim
  by_cases h₂ : q = u
  · rw [h₂,Function.update_self,Function.update_of_ne h₁] at he
    exact (hv (mem_image.mpr ⟨p,(mem_insert.mp hp).resolve_left h₁,he⟩)).elim
  rw [Function.update_of_ne h₁,Function.update_of_ne h₂] at he
  exact h ((mem_insert.mp hp).resolve_left h₁) ((mem_insert.mp hq).resolve_left h₂) he

lemma Interlocks.grow (h : D.Interlocks k d μ φ S) (a : D.Interlock k d i j v)
    (hj : j ∉ S.image μ) (hv : v ∉ S.image φ) :
    D.Interlocks k d (Function.update μ i j) (Function.update φ i v) (insert i S) := by
  refine ⟨?_,inject_update h.label hj,inject_update h.gate hv⟩
  intro t ht
  by_cases he : t = i
  · subst t
    simp only [Function.update_self]
    exact ⟨a⟩
  rw [Function.update_of_ne he,Function.update_of_ne he]
  exact h.witness _ ((mem_insert.mp ht).resolve_left he)

theorem pack_interlocks (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :
    ∃ S μ φ X' Y', D.Interlocks k 9 μ φ S ∧ X ⊆ X' ∧ Y ⊆ Y' ∧
      D.NoInterlock k X' Y' ∧ D.pressure X' Y' ≤ D.pressure X Y + 3*S.card := by
  let L := D.active.powerset.filter fun S => ∃ μ φ, D.Interlocks k 9 μ φ S
  have mem {S μ φ} (h : D.Interlocks k 9 μ φ S) : S ∈ L :=
    mem_filter.mpr ⟨mem_powerset.mpr h.sub,μ,φ,h⟩
  have h₀ : D.Interlocks k 9 id (fun _ => D.out) ∅ :=
    ⟨by simp,fun _ _ _ _ h => h,by simp⟩
  obtain ⟨S,hS,hmax⟩ := exists_max_image L Finset.card ⟨_,mem h₀⟩
  obtain ⟨μ,φ,h⟩ := (mem_filter.mp hS).2
  refine ⟨S,μ,φ,X ∪ (S ∪ S.image μ),Y ∪ S.image φ,h,subset_union_left,subset_union_left,?_,?_⟩
  · intro i j v hi hj hv a
    obtain ⟨hi,_⟩ := notMem_union.mp (notMem_union.mp hi).2
    have h' := h.grow a (notMem_union.mp (notMem_union.mp hj).2).2 (notMem_union.mp hv).2
    have := hmax _ (mem h')
    rw [card_insert_of_notMem hi] at this
    omega
  have := card_union_le X (S ∪ S.image μ)
  have := card_union_le S (S.image μ)
  have := card_union_le Y (S.image φ)
  have h₁ : (S.image μ).card ≤ S.card := card_image_le
  have h₂ : (S.image φ).card ≤ S.card := card_image_le
  unfold pressure
  omega

end QGCT.Quantum.Residual.Frame
