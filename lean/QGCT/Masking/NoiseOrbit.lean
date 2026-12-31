module

public import QGCT.Masking.NoiseRepair

/-!
# Circuits for functions with few distinct translates

Compute all distinct translated rows in parallel on the restricted
inputs. Each new coordinate selects between two previously computed
rows using a four-gate multiplexer. A list of exceptions can then be
corrected by a disjunction of minterms.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments
open Cslib.Circuits.Boolean (interpretation)

namespace Noise

variable {n : ℕ} {f g : BooleanFunction n}

def orbit (f : BooleanFunction n) : Finset (BooleanFunction n) := univ.image (translates f)

theorem Readout.orbit_le (h : Readout f g) : #(orbit f) ≤ #(orbit g) := by
  obtain ⟨p,hp⟩ := h
  let P (r : BooleanFunction n) (a : BitString n) := p (fun b => r (shift a b))
  apply le_trans _ (card_image_le (f := P) (s := orbit g))
  apply card_le_card
  intro r hr
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  refine mem_image.mpr ⟨translates g x,mem_image_of_mem _ (mem_univ x),?_⟩
  funext a
  simp only [P,translates,shift_assoc]
  exact hp (shift x a)

theorem orbit_closed (f : BooleanFunction n) (r : orbit f) (a : BitString n) :
    translates r.val a ∈ orbit f := by
  obtain ⟨x,_,he⟩ := mem_image.mp r.property
  refine mem_image.mpr ⟨shift x a,mem_univ _,?_⟩
  funext y
  rw [← he,translates,translates,translates,shift_assoc]

def row (f : BooleanFunction n) (S : Finset (Fin n)) (r : orbit f) (x : BitString n) :=
  r.val (clip S x)

def oneBit (i : Fin n) : BitString n := fun j => decide (j = i)

theorem row_step (f : BooleanFunction n) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (r : orbit f) : Synthesis interpretation (inputs n ∪ Set.range (row f S))
      {row f (insert i S) r} 4 := by
  let R := inputs n ∪ Set.range (row f S)
  let t : orbit f := ⟨_,orbit_closed f r (oneBit i)⟩
  have h₁ : (fun x : BitString n => x i) ∈ R := Set.mem_union_left _ ⟨i,rfl⟩
  have h₂ (s : orbit f) : row f S s ∈ R := Set.mem_union_right _ ⟨s,rfl⟩
  have he : row f (insert i S) r = (fun x =>
      ((! x i) && row f S r x) || (x i && row f S t x)) := by
    funext x
    cases hx : x i
    · have hh : clip (insert i S) x = clip S x := by
        funext j
        by_cases hj : j = i <;> simp [clip,hj,hx,hi]
      simp [row,hh]
    have hh : clip (insert i S) x = shift (oneBit i) (clip S x) := by
      funext j
      by_cases hj : j = i <;> simp [clip,hj,hx,hi,shift,oneBit]
    simp [row,hh,t,translates]
  rw [he]
  exact ((Synthesis.of_mem h₁).not.and (Synthesis.of_mem (h₂ r))).or
    ((Synthesis.of_mem h₁).and (Synthesis.of_mem (h₂ t)))

theorem rows_cost (f : BooleanFunction n) (S : Finset (Fin n)) :
    Synthesis interpretation (inputs n) (Set.range (row f S)) (2 + #S * (#(orbit f) * 4)) := by
  induction S using Finset.induction_on with
  | empty =>
    have hs : Synthesis interpretation (inputs n)
        (Set.range (fun b : Bool => fun _ => b)) 2 := by
      simpa using (Synthesis.family (fun b : Bool => fun _ : BitString n => b)
        (fun _ => 1) (fun b => Synthesis.const (s := inputs n) b))
    refine hs.mono .rfl ?_ (by simp)
    rintro _ ⟨r,rfl⟩
    have he (x : BitString n) : clip ∅ x = origin n := by funext i; simp [clip,origin]
    exact ⟨r.val (origin n),by funext x; simp [row,he]⟩
  | @insert i S hi ih =>
    have hs := ih.trans (Synthesis.family _ (fun _ => 4) (row_step f S i hi))
    exact hs.mono .rfl .rfl (by simp [card_insert_of_notMem hi]; exact le_of_eq (by ring))

theorem orbit_cost (f : BooleanFunction n) : size f ≤ 2 + n * (#(orbit f) * 4) := by
  have hh : f ∈ Set.range (row f univ) := by
    refine ⟨⟨translates f (origin n),mem_image_of_mem _ (mem_univ _)⟩,?_⟩
    funext x
    have he : clip univ x = x := by funext i; simp
    simp [row,translates,he]
  exact ((rows_cost f univ).mono .rfl (Set.singleton_subset_iff.mpr hh)
    (show _ ≤ 2 + n * (#(orbit f) * 4) by simp)).complexity_le

theorem edits_cost (f g : BooleanFunction n) :
    size f ≤ size g + edits f g * (2*n+2) + 5 := by
  let S := univ.filter fun x => f x ≠ g x
  let t : BooleanFunction n := fun x => decide (x ∈ S)
  have ht : size t ≤ #S * (2*n+2) + 1 := by
    have hh := Synthesis.exists_mem S (fun y x => decide (x = y)) (fun _ => 2*n+1)
      (fun y _ => Boolean.synthesis_minterm id y)
    simpa [size,t] using hh.complexity_le
  have he : (fun x => g x ^^ t x) = f := by
    funext x
    unfold t S
    simp only [mem_filter,mem_univ,true_and]
    cases f x <;> cases g x <;> decide
  have hh := Boolean.complexity_xor_le g t
  rw [he] at hh
  change size f ≤ size g + #S * (2*n+2) + 5
  change size f ≤ size g + size t + 4 at hh
  omega

theorem cost_of_repair {r : ℕ} (h : ∃ u, Readout u g ∧ edits f u ≤ r) :
    size f ≤ 2 + n * (#(orbit g) * 4) + r * (2*n+2) + 5 := by
  obtain ⟨u,hu,he⟩ := h
  apply le_trans (edits_cost f u)
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (Nat.mul_le_mul_right _ he)
  exact (orbit_cost u).trans (by gcongr 2 + n * (?_ * 4); exact hu.orbit_le)

end Noise

end QGCT.Masking
