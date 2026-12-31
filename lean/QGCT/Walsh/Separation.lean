module

public import QGCT.Walsh.Faults

/-!
# Two disjointness bounds from a single matrix approximation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Walsh

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry (panel panel_truth panel_length panel_decode series_vars panel_read)
open QGCT.Swap (resources)
open Matrix
variable {d n p q t r : ℕ} {f : Word → Bool}

variable {g : Word → Bool} {b : Bool} {E : Finset Word} {A : Board d}

def Shortfall (A : Board d) (f : Word → Bool) (p q : ℕ) (b : Bool) (e r : ℕ) :=
  (2:ℝ)^d * ((A.rank:ℝ) + e + r) + loss A (signs f d p q b) univ ≤ ((2:ℝ)^d)^2

theorem many_reports (h : Shortfall A f p q b E.card r) :
    r ≤ (uncovered f E d p q b).card := by
  have hh := h.trans (defects f E p q b A)
  have ht := le_of_mul_le_mul_left (le_of_add_le_add_right hh)
    (by positivity : (0:ℝ) < 2^d)
  exact_mod_cast le_of_add_le_add_left ht

theorem necessary {c : Bool} (hc : Uniform g (width d p q) c)
    (he : sameAt f g E (width d p q)) (b : Bool) (A : Board d) :
    ((2:ℝ)^d)^2 ≤ (2:ℝ)^d * ((A.rank:ℝ) + E.card + (errors g d p q c).card) +
      loss A (signs f d p q b) univ := by
  let S := keep g d p q c \ touchedBy E d p q
  have hz (y) (hy : y ∈ S) (x) :
      exactMatrix (c ^^ b) x y = signs f d p q b x y := by
    obtain ⟨hk,ht⟩ := mem_sdiff.mp hy
    have hn : test p q b x y ∉ E :=
      fun h => ht (mem_filter.mpr ⟨mem_univ _,_,h,belongs p q b x y⟩)
    rw [← block hc b hk x]
    simp only [signs,Matrix.of_apply,he _ (size ..) hn]
  have hl := distance A (c ^^ b) S
  rw [loss_eq A _ _ _ hz] at hl
  have hu := hl.trans (add_le_add_right (loss_mono _ _ (subset_univ _)) _)
  have hh : (touchedBy E d p q).card ≤ E.card :=
    (distinct d p q).touched_le E _ _ _ _
  have ht := total g d p q c
  have hU : (keep g d p q c).card ≤ S.card + (touchedBy E d p q).card := by
    apply (card_le_card (show keep g d p q c ⊆ S ∪ touchedBy E d p q by
      intro y hy
      by_cases hm : y ∈ touchedBy E d p q
      · exact mem_union_right _ hm
      exact mem_union_left _ (mem_sdiff.mpr ⟨hy,hm⟩))).trans (card_union_le ..)
  have hc' : (2:ℝ)^d ≤ S.card + (E.card:ℝ) + (errors g d p q c).card := by
    exact_mod_cast (show 2^d ≤ S.card + E.card + (errors g d p q c).card by omega)
  nlinarith only [hu,mul_le_mul_of_nonneg_left hc' (by positivity : (0:ℝ) ≤ 2^d)]

def shrink {s : ℕ} (C : Cloud f n s) (h : r ≤ s) : Cloud f n r where
  base := C.base
  sample := C.sample ∘ Fin.castLE h
  base_length := C.base_length
  sample_length := fun _ => C.sample_length _
  dark := C.dark
  light := fun _ => C.light _
  same := fun _ => C.same _
  orthogonal := fun _ _ _ hu hv => Fin.ext
    (congrArg (@Fin.val s) (C.orthogonal _ _ _ hu hv))

theorem many_witnesses (h : Shortfall A f p q b E.card r) (hr : 2*r ≤ 2^d)
    (he : sameAt f g E (width d p q)) : Nonempty (Cloud g (width d p q) r) := by
  rcases crossing g d p q with ⟨c,hc,⟨C⟩⟩|⟨m,hm,⟨C⟩⟩
  · have ht := h.trans (necessary hc he b A)
    have hu := le_of_mul_le_mul_left (le_of_add_le_add_right ht)
      (by positivity : (0:ℝ) < 2^d)
    exact ⟨shrink C (by exact_mod_cast le_of_add_le_add_left hu)⟩
  exact ⟨shrink C (by omega)⟩
end QGCT.Walsh
