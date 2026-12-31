module

public import QGCT.Masking.QueryPairsExposure

/-!
# Sparse indicators span all derivative columns at any order

Project a truth table onto the representatives of a two-element
translation quotient. Its individual entries remain individual
coordinates, preserving degree. The sparse assumption now yields
a full face in every orientation on that quotient.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Langlands.Arithmetic
open scoped Classical

namespace Coherent.Pairs

open Witness PlaceGram

variable {n m q : ℕ} {F : Finset (BooleanFunction n)} {x : BooleanFunction n}
    {a b : BitString n} {i : Fin n}

theorem pull_expansion {p : BooleanFunction m → ℂ} (hp : Expansion q p)
    (u : BitString m → BitString n) : Expansion q (fun f => p (f ∘ u)) := by
  induction hp with
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | supported p S hs hh =>
    exact Expansion.supported _ (S.image u) (card_image_le.trans hs)
      (fun f g h => hh _ _ (fun i hi => h _ (mem_image_of_mem _ hi)))

def select (i : Fin n) (a b y : BitString n) :=
  if shift a y i then shift b y else shift a y

def clip (i : Fin n) (f : BooleanFunction n) : BooleanFunction n :=
  fun y => if y i then false else f y

theorem select_table (hi : a i ≠ b i) (f : BooleanFunction n) :
    pairTable (clip i f) a b = f ∘ select i a b := by
  funext y
  have hh : shift a y i ≠ shift b y i := by simpa [shift]
  simp only [pairTable,translates,clip,Function.comp_apply,select]
  cases ha : shift a y i <;> cases hb : shift b y i <;> simp_all

theorem projects (i : Fin n) (a b : BitString n) (x : BooleanFunction n) :
    pairTable x a b = (fun z => x z ^^ x (shift (shift a b) z)) ∘ select i a b := by
  funext y
  have ha : shift (shift a b) (shift a y) = shift b y := by
    rw [Noise.shift_assoc,shift_comm (shift a b),shift_twice]
  have hb : shift (shift a b) (shift b y) = shift a y := by
    rw [Noise.shift_assoc,shift_comm (shift a b),shift_comm a b,shift_twice]
  simp only [pairTable,translates,Function.comp_apply,select]
  split <;> simp [ha,hb,Bool.xor_comm]

theorem Covers.faces_select (hf : Covers F q) (hi : a i ≠ b i) :
    Faces (fun f => f ∘ select i a b ∈ family F) q := by
  intro S hS
  refine ⟨fun _ => false,fun f hh => ?_⟩
  let T := S.filter (fun y => clip i f y)
  have he : Entropy.table T = clip i f := by
    funext y
    by_cases hy : y ∈ S
    · simp [Entropy.table,T,hy]
    simp [Entropy.table,T,hy,clip,hh y hy]
  exact mem_family.mpr ⟨_,hf T ((card_filter_le ..).trans hS),a,b,by rw [he,select_table hi]⟩

theorem Covers.no_gains (hf : Covers F q) (x : BooleanFunction n) : ¬ Gains F q x := by
  rw [gains_iff]
  rintro ⟨a,b,h⟩
  by_cases he : a = b
  · subst b
    exact h.out (mem_family.mpr ⟨_,hf ∅ (by simp),a,a,by funext y; simp [pairTable]⟩)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  obtain ⟨p,hp,hx,hf'⟩ := h.polynomial
  let u := select i a b
  let g := fun z => x z ^^ x (shift (shift a b) z)
  let G := univ.filter (fun f => f ∘ u ∈ family F)
  have hg : Possible G g q := by
    rw [projects i a b x] at hx
    exact polynomial_possible (pull_expansion hp u)
      ⟨hx,fun f h => hf' _ (mem_filter.mp h).2⟩
  obtain ⟨E,hg,hE⟩ := hg
  have hh := E.face_bound (hf.faces_select hi) (ε := 0) le_rfl
    (fun f h => (hE f (mem_filter.mpr ⟨mem_univ _,h⟩)).le) g
  exact hg.not_ge (by simpa using hh)

theorem Covers.saturated (hf : Covers F q) :
    (Witness.gram (power n 2 q) F).rank = (Witness.gram (power n 2 q) univ).rank := by
  have he : space (family F) q = space (family univ) q := by
    apply le_antisymm (space_mono (family_mono (subset_univ _)))
    rw [space_le_iff]
    intro y hy h
    obtain ⟨x,_,a,b,rfl⟩ := mem_family.mp hy
    exact hf.no_gains x (gains_iff.mpr ⟨a,b,h⟩)
  rw [family_rank,family_rank,he]

end Coherent.Pairs

end QGCT.Masking
