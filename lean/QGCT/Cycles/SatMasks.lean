module

public import QGCT.Cycles.SatSupport

/-!
# A fixed collection of input masks for binary SAT

Read the leading bit and every disjoint triple once. Then omit the leading
bit and one coordinate from each triple in all possible ways. No witness
bits are marked.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

abbrev Choice (n : ℕ) := Fin ((n-1)/3) → Fin 3

def leading (n : ℕ) : Finset (Fin n) := univ.filter (fun i => i.val = 0)

def omitted (c : Choice n) : Finset (Fin n) :=
  univ.image fun i => coordinate i (c i)

def visible (c : Choice n) : Finset (Fin n) :=
  (univ \ leading n) \ omitted c

def masks (n : ℕ) : Finset (Finset (Fin n)) :=
  insert (leading n) ((univ.image (block (n := n))) ∪ (univ.image (visible (n := n))))

theorem card_leading (n : ℕ) : (leading n).card = min n 1 := by
  cases n with
  | zero => simp [leading]
  | succ n =>
    have he : leading (n+1) = {0} := by
      ext i
      simp only [leading, mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => Fin.ext h, fun h => h ▸ rfl⟩
    simp [he]

theorem card_omitted (c : Choice n) : (omitted c).card = (n-1)/3 := by
  have hi : Function.Injective (fun i => coordinate (n := n) i (c i)) := by
    intro a b hab
    have := congrArg Fin.val hab
    simp only [coordinate] at this
    have := (c a).isLt
    have := (c b).isLt
    omega
  rw [omitted, card_image_of_injective _ hi, card_univ, Fintype.card_fin]

theorem card_visible (c : Choice n) : (visible c).card = 2*n/3 := by
  have hs : omitted c ⊆ univ \ leading n := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    simp [leading, coordinate]
  rw [visible, card_sdiff_of_subset hs, card_sdiff_of_subset (subset_univ _),
    card_omitted, card_leading, card_univ, Fintype.card_fin]
  omega

theorem card_masks (n : ℕ) :
    (masks n).card ≤ 1 + (n-1)/3 + 3^((n-1)/3) := by
  unfold masks
  refine (card_insert_le _ _).trans ?_
  have h := card_union_le (univ.image (block (n := n))) (univ.image (visible (n := n)))
  have ha := card_image_le (s := univ) (f := block (n := n))
  have hb := card_image_le (s := univ) (f := visible (n := n))
  rw [card_univ, Fintype.card_fin] at ha
  rw [card_univ] at hb
  have hc : Fintype.card (Choice n) = 3^((n-1)/3) := by simp [Choice]
  omega

theorem width_masks {S : Finset (Fin n)} (hs : S ∈ masks n) : S.card ≤ max 3 (2*n/3) := by
  rcases mem_insert.mp hs with rfl|h
  · rw [card_leading]
    omega
  rcases mem_union.mp h with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rw [card_block]
    omega
  obtain ⟨c,_,rfl⟩ := mem_image.mp h
  rw [card_visible]
  omega

def covered (S : Finset (Fin n)) : Prop :=
  ∃ U ∈ masks n, S ⊆ U

def forbidden (S : Finset (Fin n)) : Prop :=
  (∃ j ∈ S, j.val = 0) ∨ (∃ i : Fin ((n-1)/3), block (n := n) i ⊆ S)

theorem covered_or_forbidden (S : Finset (Fin n)) : covered S ∨ forbidden S := by
  by_cases hf : forbidden S
  · exact .inr hf
  left
  have h (i : Fin ((n-1)/3)) : ∃ j, coordinate (n := n) i j ∉ S := by
    by_contra! hn
    refine hf (.inr ⟨i,?_⟩)
    intro a ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp ha
    exact hn j
  choose c hc using h
  refine ⟨visible (n := n) c, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _
    (mem_univ c))), ?_⟩
  intro j hj
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ j,fun hn =>
    hf (.inl ⟨j,hj,(mem_filter.mp hn).2⟩)⟩,?_⟩
  intro hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hn
  exact hc i hj

theorem covered_obstruction {S : Finset (Fin n)} (h : forbidden S) :
    ∃ T ⊆ S, covered T ∧ forbidden T := by
  rcases h with ⟨j,hj,hz⟩|⟨i,hi⟩
  · exact ⟨{j}, singleton_subset_iff.mpr hj, ⟨leading n, mem_insert_self _ _,
      singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩,
      .inl ⟨j,mem_singleton_self _,hz⟩⟩
  exact ⟨block i, hi, ⟨block i, mem_insert_of_mem (mem_union_left _
    (mem_image_of_mem _ (mem_univ i))),Subset.rfl⟩, .inr ⟨i,Subset.rfl⟩⟩

end PrefixGeometry

end QGCT.Cycles
