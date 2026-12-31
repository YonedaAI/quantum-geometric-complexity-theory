module

public import QGCT.Cycles.SatCloudDeficit

/-!
# Interpolation of low-order interactions on Boolean panels

Pull raw scores through arbitrary unary layouts. The square-free
monomials of order at most r form a family independent on the
complete panel.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace PolynomialPanel

def bits (d : ℕ) (x : Word) : BitString d := fun i => (x[i.val]?).getD false

theorem bits_word (u : BitString d) : bits d (List.ofFn u) = u := by
  funext i
  simp [bits,i.isLt]

theorem word_layout (d : ℕ) : Layout (fun u : BitString (d+1) => List.ofFn u) := by
  intro p
  by_cases hp : p < d+1
  · exact ⟨⟨p,hp⟩,fun u v he => by simp only [List.getElem?_ofFn,dite_eq_left hp,he]⟩
  exact ⟨0,fun u v _ => by simp only [List.getElem?_ofFn,dite_eq_right hp]⟩

theorem pull {F : BitString d → Word} (hF : Layout F) (hl : ∀ u, (F u).length = n)
    {g : Word → ℝ} (h : Reads n k g) :
    Local d k (fun x => g (F (bits d x))) := by
  obtain ⟨S,hs,he⟩ := h
  choose a ha using hF
  refine ⟨S.image (fun i => a i.val),card_image_le.trans hs,fun x y _ _ hh =>
    he _ _ (hl _) (hl _) (fun i hi => ha _ _ _ ?_)⟩
  exact congrArg (fun t : Option Bool => t.getD false)
    (hh _ (mem_image_of_mem _ hi))

theorem score {F : BitString d → Word} (hF : Layout F) (hl : ∀ u, (F u).length = n)
    (h : Threshold f n k) :
    ∃ g : Word → ℝ, Low d k g ∧ ∀ u, f (F u) = true ↔ 0 < g (List.ofFn u) := by
  obtain ⟨m,a,ha,he⟩ := h
  refine ⟨fun x => ∑ i, a i (F (bits d x)),Low.family (fun i => pull hF hl (ha i))
    (fun _ _ => rfl),fun u => ?_⟩
  simp only [bits_word,he _ (hl _)]

def ball (d r : ℕ) : Finset (Finset (Fin d)) :=
  univ.filter fun S => S.card ≤ r

def basis (S : Finset (Fin d)) (x : Word) : ℝ :=
  if ∀ i ∈ S, bits d x i = true then 1 else 0

def poly (a : ball d r → ℝ) (x : Word) := ∑ S, a S * basis S.val x

theorem poly_low (a : ball d r → ℝ) : Low d r (poly a) := by
  refine Low.family (a := fun S : ball d r => fun x => a S * basis S.val x)
    (fun S => ?_) (fun _ _ => rfl)
  refine ⟨S.val,(mem_filter.mp S.property).2,fun x y _ _ he => ?_⟩
  have h : (∀ i ∈ S.val, bits d x i = true) ↔ ∀ i ∈ S.val, bits d y i = true :=
    forall_congr' fun i => forall_congr' fun hi => by simp only [bits,he i hi]
  simp only [basis,h]

def point (S : Finset (Fin d)) : BitString d := fun i => decide (i ∈ S)

theorem basis_point (S T : Finset (Fin d)) :
    basis S (List.ofFn (point T)) = if S ⊆ T then 1 else 0 := by
  simp only [basis,bits_word,point,decide_eq_true_iff]
  split <;> rename_i h
  · exact (ite_eq_left (show S ⊆ T from h)).symm
  exact (ite_eq_right (show ¬ S ⊆ T from h)).symm

theorem poly_faithful {a : ball d r → ℝ} (h : ∀ u : BitString d, poly a (List.ofFn u) = 0) :
    a = 0 := by
  by_contra ha
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  let nonzero := univ.filter fun S => a S ≠ 0
  obtain ⟨S,hs,hm⟩ := exists_min_image nonzero (fun S => S.val.card)
    ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hz := h (point S.val)
  unfold poly at hz
  rw [sum_eq_single_of_mem S (mem_univ _) ?_,basis_point,ite_eq_left (Subset.refl _),
    mul_one] at hz
  · exact (mem_filter.mp hs).2 hz
  intro T _ hT
  rw [basis_point]
  by_cases he : a T = 0
  · rw [he,zero_mul]
  rw [ite_eq_right (fun hts => hT (Subtype.ext (eq_of_subset_of_card_le hts
    (hm T (mem_filter.mpr ⟨mem_univ _,he⟩))))),mul_zero]

end PolynomialPanel


end CloudGeometry

end QGCT.Cycles
