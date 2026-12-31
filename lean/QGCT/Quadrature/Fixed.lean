module

public import QGCT.Quadrature.Anchor
public import QGCT.Quadrature.Realization
public import Mathlib.Data.Finset.Sort

/-!
# A doubly exponential bound for one fixed witness order
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Quadrature

variable {I : Type*} [DecidableEq I]
open Langlands.Arithmetic

variable [Fintype I]

theorem half {W : Finset I} {a : I} (ha : a ∈ W) {c : Finset I → ℂ}
    (hc : Increment W a c) :
    2 ^ (W.card - 1) ≤ (support W c).card := by
  have he : Set.InjOn (insert a : Finset I → Finset I) ↑(W.erase a).powerset := by
    intro U hu V hv hh
    have h₁ : a ∉ U := fun e => (mem_erase.mp (mem_powerset.mp hu e)).1 rfl
    have h₂ : a ∉ V := fun e => (mem_erase.mp (mem_powerset.mp hv e)).1 rfl
    simpa [h₁,h₂] using congrArg (fun S : Finset I => S.erase a) hh
  have hs : ((W.erase a).powerset.image (insert a)) ⊆ support W c := by
    intro S hS
    obtain ⟨U,hu,rfl⟩ := mem_image.mp hS
    have hx : insert a U ⊆ W :=
      insert_subset ha ((mem_powerset.mp hu).trans (erase_subset _ _))
    refine mem_filter.mpr ⟨mem_powerset.mpr hx,?_⟩
    rw [increment_forces ha hc hx (mem_insert_self _ _)]
    simp
  have hh := card_le_card hs
  rwa [card_image_of_injOn he,card_powerset,card_erase_of_mem ha] at hh

section
variable {J : Type*} [LinearOrder J] [Fintype J] {W : Finset J} {c : Finset J → ℂ}

/-- The fixed formula may use an additive constant b. -/
def Fixed (W : Finset J) (b : ℂ) (c : Finset J → ℂ) : Prop :=
  ∀ L : List J, L.Pairwise (· < ·) → L.toFinset ⊆ W →
    b + ∑ S ∈ W.powerset, c S * traceAt W L S = if L = [] then 0 else 1

theorem Fixed.increment {b : ℂ} (h : Fixed W b c) (hw : W.Nonempty) :
    Increment W (W.min' hw) c := by
  intro A hA hne
  let L := A.sort (· ≤ ·)
  have he : L.toFinset = A := sort_toFinset _ _
  have ho : L.Pairwise (· < ·) := A.sortedLT_sort.pairwise
  have h' : (W.min' hw :: L).Pairwise (· < ·) := by
    refine List.pairwise_cons.mpr ⟨fun j hj => ?_,ho⟩
    have ha : j ∈ A := he ▸ List.mem_toFinset.mpr hj
    exact lt_of_le_of_ne (min'_le W _ (hA ha)) (fun hh => hne (hh.symm ▸ ha))
  refine ⟨L,he,?_⟩
  have h₁ := h _ h' (by rw [List.toFinset_cons,he]; exact insert_subset (min'_mem _ _) hA)
  have h₂ := h _ ho (he.symm ▸ hA)
  have hz : A = ∅ ↔ L = [] := by rw [← he,List.toFinset_eq_empty_iff]
  simp only [List.cons_ne_nil, ↓reduceIte,hz] at h₁ h₂ ⊢
  split_ifs at * <;> linear_combination h₁ - h₂

theorem fixed_lower {b : ℂ} (h : Fixed W b c) (hw : W.Nonempty) :
    2 ^ (W.card - 1) ≤ (support W c).card :=
  half (min'_mem W hw) (h.increment hw)

end

open Alignment Pairing
theorem fixed_trace {J : Type*} [LinearOrder J] [Fintype J]
    (o : J) (b : ℂ) (c : Finset J → ℂ) (hw : (rows o).Nonempty)
    (h : ∀ g : J → Bool, g o = false →
      b + ∑ S ∈ (rows o).powerset, c S * tracePair o g S = (answer g : ℂ)) :
    2 ^ ((rows o).card - 1) ≤ (support (rows o) c).card := by
  refine fixed_lower (b := b) ?_ hw
  intro L hl hu
  have he : o ∉ L.toFinset := fun ho => in_rows.mp (hu ho) rfl
  have hx := h (subsetBits L.toFinset) (by simp [subsetBits,he])
  simp_rw [realization o L hl hu] at hx
  rw [hx,answer]
  have hz : (∃ i, subsetBits L.toFinset i = true) ↔ L ≠ [] := by
    cases L <;> simp [subsetBits]
  simp only [hz]
  split_ifs <;> simp_all
end QGCT.Quadrature
