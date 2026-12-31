module

public import QGCT.Swap.Gauge

/-!
# Recovering panel coordinates by individual suffix bits
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel

structure Sampling (d : ℕ) where
  raw : Fin d → Fin (length d)
  decode : Fin d → Option Bool → Bool
  tail : ∀ j, 24 ≤ (raw j).val
  correct : ∀ j v i, lane i → decode j (word v i)[(raw j).val]? = v j

theorem coordinate (hd : 0 < d) (j : Fin d) :
    ∃ (l : Fin (length d)) (χ : Option Bool → Bool),
      24 ≤ l.val ∧ ∀ (v : BitString d) i, lane i → χ (word v i)[l.val]? = v j := by
  let z : BitString d := fun _ => false
  let u := flip j z
  have hn : word z 1 ≠ word u 1 := by
    intro he
    have hh : z = u := distinct (in_region z 1) (he.symm ▸ in_region u 1)
    exact flip_ne j z hh.symm
  have h : ∃ l : ℕ, (word z 1)[l]? ≠ (word u 1)[l]? := by
    by_contra! he
    exact hn (List.ext_getElem? he)
  obtain ⟨l,hl⟩ := h
  have hu : l < length d := by
    by_contra! hx
    exact hl (by rw [List.getElem?_eq_none (by rw [word_length hd _ (.inl rfl)];omega),
      List.getElem?_eq_none (by rw [word_length hd _ (.inl rfl)];omega)])
  have he : 24 ≤ l := by
    by_contra! hx
    have ha (v : BitString d) : (word v 1)[l]? = (Triples.Front.startBits 1)[l]? :=
      (restrict_word v (.inl rfl)) ▸ branch_before hx 1 (word v 1)
    exact hl ((ha z).trans (ha u).symm)
  obtain ⟨a,ha⟩ := word_layout hd 1 l
  have hj : a = j := by
    by_contra hx
    exact hl (ha z u (by simp [u,Cycles.CloudGeometry.flip,hx]))
  subst a
  refine ⟨⟨l,hu⟩,fun t => decide (t ≠ (word z 1)[l]?),he,fun v i hi => ?_⟩
  change decide ((word v i)[l]? ≠ (word z 1)[l]?) = v j
  rw [← restrict_word v hi,branch_after he]
  by_cases hb : v j = true
  · have hh : (word v 1)[l]? = (word u 1)[l]? := ha v u (by simp [u,Cycles.CloudGeometry.flip,z,hb])
    simp [hb,hh,Ne.symm hl]
  have hh : (word v 1)[l]? = (word z 1)[l]? := ha v z (Bool.eq_false_iff.mpr hb)
  simp [hh,Bool.eq_false_iff.mpr hb]

def sampling (hd : 0 < d) : Sampling d := by
  choose p χ h h' using coordinate hd
  exact ⟨p,χ,h,h'⟩

namespace Sampling

def read (P : Sampling d) (x : Word) : BitString d :=
  fun j => P.decode j x[(P.raw j).val]?

theorem input (P : Sampling d) (v : BitString d) {i : ℕ} (hi : lane i) : P.read (word v i) = v :=
  funext (fun j => P.correct j v i hi)

def part (P : Sampling d) (S : Finset (Fin d)) (x : Word) :=
  ∑ j ∈ S, P.read x j

theorem cost (P : Sampling d) (S : Finset (Fin d)) :
    Low (length d) S.card (fun x => orientation (P.part S x)) := by
  apply Low.local_term
  refine ⟨S.image P.raw,card_image_le,fun x y _ _ he => ?_⟩
  apply congrArg orientation
  exact sum_congr rfl (fun j hj => congrArg (P.decode j) (he _ (mem_image_of_mem _ hj)))

end Sampling
end QGCT.Swap
