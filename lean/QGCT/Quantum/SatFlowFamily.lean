module

public import QGCT.Quantum.SatFlowDictionary

/-!
# Simultaneously hard restrictions for half of the dictionaries
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatFlow

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

open scoped Classical

variable {L n k b m : ℕ} {C : Circuit signature L 1}
    {A B T : Finset (BitString n)} {x y : BitString n}
    {e : BitString n → BitString L}

open QGCT.Quantum.Unbranched

variable {R P : Finset (Pins C)} {v w : Pins C}

variable {d : BitString (Span b) → BitString L} {f : Dictionary b}
    {u v' : BitString (Count b)}

def Specializes (b : ℕ) (d : BitString (Span b) → BitString L) :=
  ∀ f u, Prefix.sat.language.slice L (d (hybrid f u)) = lookupParity f u

def bind (d : BitString (Span b) → BitString L) (f : Dictionary b)
    (u : BitString (Count b)) := d (hybrid f u)

lemma Projection.bind (hd : Projection d) (f : Dictionary b) :
    Projection (SatFlow.bind d f) := by
  intro i
  rcases hd i with ⟨c,hc⟩ | ⟨j,hj⟩
  · exact .inl ⟨c,fun _ => hc _⟩
  refine Fin.addCases (m:=Count b) (n:=Rows b)
    (motive := fun j => (∀ x, d x i = x j) →
      (∃ c, ∀ x, SatFlow.bind d f x i = c) ∨ ∃ k, ∀ x, SatFlow.bind d f x i = x k)
    ?_ ?_ j hj
  · exact fun k h => .inr ⟨k,fun x => by simp [SatFlow.bind,h,hybrid]⟩
  exact fun k h => .inl ⟨f ((number b).symm k),fun x => by simp [SatFlow.bind,h,hybrid]⟩

lemma Specializes.response (h : Specializes b d) (hc : ComputesSAT C) (f : Dictionary b) :
    SatFlow.response C (bind d f) = lookupParity f := by
  funext u
  rw [SatFlow.response,hc,single_apply,bind,h]

def partner (f : Dictionary b) : Dictionary b := f + parity b

lemma partner_partner (f : Dictionary b) : partner (partner f) = f := by
  funext u
  simp [partner,Bool.add_eq_xor]

lemma complementary (f : Dictionary b) (u : BitString (Count b)) :
    lookupParity (partner f) u = (lookupParity f u ^^ parity (Count b) u) := by
  have h : chosen (partner f) u = chosen f u + fun i : Fin (Rows b) => parity b (row u i) := rfl
  rw [lookupParity,h,parity,parityOn_add]
  change (lookupParity f u ^^ parity (Rows b) (fun i => parity b (row u i))) = _
  rw [row_parity]

lemma sensitivity_pair (f : Dictionary b) :
    Count b ≤ sensitivity (lookupParity f) + sensitivity (lookupParity (partner f)) := by
  have hs : boundary (parity (Count b)) univ ⊆
      boundary (lookupParity f) univ ∪ boundary (lookupParity (partner f)) univ := by
    intro z hz
    obtain ⟨hx,hy,hd,hp⟩ := mem_boundary.mp hz
    by_cases h : lookupParity f z.1 = lookupParity f z.2
    · refine mem_union_right _ (mem_boundary.mpr ⟨hx,hy,hd,?_⟩)
      rw [complementary,complementary,h]
      simpa using hp
    exact mem_union_left _ (mem_boundary.mpr ⟨hx,hy,hd,h⟩)
  refine (parity_sensitivity _).trans ?_
  unfold sensitivity
  rw [← add_div]
  have h := (card_le_card hs).trans (card_union_le _ _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

def hard (b : ℕ) := univ.filter fun f : Dictionary b =>
  Count b ≤ 2*sensitivity (lookupParity f)

@[simp] lemma mem_hard :
    f ∈ hard b ↔ Count b ≤ 2*sensitivity (lookupParity f) := by simp [hard]

theorem hard_many (b : ℕ) : 2^(Rows b) ≤ 2*(hard b).card := by
  have hu : (univ : Finset (Dictionary b)) ⊆ hard b ∪ (hard b).image partner := by
    intro f _
    by_cases he : f ∈ hard b
    · exact mem_union_left _ he
    refine mem_union_right _ (mem_image.mpr ⟨partner f,mem_hard.mpr ?_,partner_partner _⟩)
    rw [mem_hard] at he
    linarith only [he,sensitivity_pair f]
  have hn := (card_le_card hu).trans
    ((card_union_le _ _).trans (Nat.add_le_add le_rfl card_image_le))
  simpa [Dictionary,SatTrace.words,Rows,two_mul] using hn

end QGCT.Quantum.SatFlow
