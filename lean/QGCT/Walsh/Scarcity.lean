module

public import QGCT.Walsh.Price
public import QGCT.Walsh.Joint

/-!
# Every set of exact columns gives an obstruction to simultaneous compression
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

open Factorization
variable {A : Board d} {B θ : ℝ} {g : Word → Bool} {b : Bool} {E : Finset Word}

def Scarce (f : Word → Bool) (d p q : ℕ) (b : Bool) (m : ℕ) :=
  ∀ (c : Bool) (S : Finset (BitString d)),
    (∀ y ∈ S, ∀ x, signs f d p q b x y = exactMatrix c x y) → S.card + m ≤ 2^d

theorem scarce {m : ℕ} (hb : Budget A B) (hθ : θ ≤ 1)
    (h : (2:ℝ)^d * (credit A.rank B θ (2^d) + m) + loss A (signs f d p q b) univ ≤
      ((2:ℝ)^d)^2) : Scarce f d p q b m := by
  intro c S hs
  have hl := uniform hb hθ c S
  rw [loss_eq A _ (signs f d p q b) _ (fun j hj i => (hs j hj i).symm)] at hl
  have hu := hl.trans (add_le_add_right (loss_mono _ _ (subset_univ _)) _)
  have hh : (2:ℝ)^d * (S.card + (m:ℝ)) ≤ (2:ℝ)^d * 2^d := by nlinarith only [hu,h]
  exact_mod_cast le_of_mul_le_mul_left hh (by positivity : (0:ℝ) < 2^d)

theorem Scarce.reports (h : Scarce f d p q b (E.card+r)) :
    r ≤ (uncovered f E d p q b).card := by
  have he := h b (correct f d p q b) (by
    intro y hy x
    have hu := (mem_filter.mp hy).2 x
    have hh : f (test p q b x y) = (b ^^ (x ⬝ᵥ y)) :=
      Bool.eq_iff_iff.mpr (hu.trans (value ..))
    simp only [signs,Matrix.of_apply,hh,exactMatrix,kernel])
  have := budget f E d p q b
  omega

theorem Scarce.supports (h : Scarce f d p q b (E.card+r)) (hr : 2*r ≤ 2^d)
    (he : sameAt f g E (width d p q)) : Nonempty (Cloud g (width d p q) r) := by
  rcases crossing g d p q with ⟨c,hc,⟨C⟩⟩|⟨m,hm,⟨C⟩⟩
  · let S := keep g d p q c \ touchedBy E d p q
    have hh := h (c ^^ b) S (by
      intro y hy x
      obtain ⟨hk,ht⟩ := mem_sdiff.mp hy
      have hn : test p q b x y ∉ E :=
        fun h => ht (mem_filter.mpr ⟨mem_univ _,_,h,belongs p q b x y⟩)
      rw [← block hc b hk x]
      simp only [signs,Matrix.of_apply,he _ (size ..) hn])
    have ht : (touchedBy E d p q).card ≤ E.card :=
      (distinct d p q).touched_le E _ _ _ _
    have hh' := total g d p q c
    have hb : (keep g d p q c).card ≤ S.card + (touchedBy E d p q).card := by
      have hu : keep g d p q c ⊆ S ∪ touchedBy E d p q := by
        intro y hy
        by_cases hm : y ∈ touchedBy E d p q
        · exact mem_union_right _ hm
        exact mem_union_left _ (mem_sdiff.mpr ⟨hy,hm⟩)
      exact (card_le_card hu).trans (card_union_le ..)
    exact ⟨shrink C (by omega)⟩
  exact ⟨shrink C (by omega)⟩
end QGCT.Walsh
