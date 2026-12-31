module

public import QGCT.LinearRank.Gates

/-!
# A symmetric six-bit experiment

A rank averaged over independent random rows is invariant under a simultaneous
permutation of the row labels. For now we use just this invariance, so every
probabilistic identity reduces to exact counting on a 64-element type.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank

open scoped Classical BigOperators
open Finset

abbrev Pair := Bool × Bool
abbrev Label := Pair × Pair
abbrev Row := Label × Pair
abbrev Bit := Table Row
abbrev Bits := Tables Row

def x₁ (x : Row) := x.1.1.1
def x₂ (x : Row) := x.1.1.2
def x₃ (x : Row) := x.1.2.1
def x₄ (x : Row) := x.1.2.2
def x₅ (x : Row) := x.2.1
def x₆ (x : Row) := x.2.2

def first : Bits := {x₁} ∪ {x₂}
def second : Bits := {x₃} ∪ {x₄}
def third : Bits := {x₅} ∪ {x₆}
def four : Bits := first ∪ second
def six : Bits := four ∪ third

/-- A common permutation of the rows is the only symmetry imposed. -/
def Symmetric (p : Rank Bit) : Prop := ∀ (e : Equiv.Perm Row) (S : Bits),
  p.value ((fun f : Bit => f ∘ e) '' S) = p.value S

/-- Having the same histogram of values is sufficient to permute one
observable into the other. The observable can be a tuple of bits. -/
theorem exists_rowPerm {β : Type*} [DecidableEq β] (f g : Row → β)
    (h : ∀ y, Fintype.card {x // f x = y} = Fintype.card {x // g x = y}) :
    ∃ e : Equiv.Perm Row, ∀ x, f (e x) = g x := by
  let d := fun y => Fintype.equivOfCardEq (h y).symm
  refine ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight d).trans (Equiv.sigmaFiberEquiv f)), ?_⟩
  intro x
  exact (d (g x) ⟨x, rfl⟩).property

namespace Symmetric

variable {p : Rank Bit} (s : Symmetric p)

include s

theorem single (f g : Bit)
    (h : ∀ y, Fintype.card {x // f x = y} = Fintype.card {x // g x = y}) :
    p.value {f} = p.value {g} := by
  obtain ⟨e, he⟩ := exists_rowPerm f g h
  simpa only [Set.image_singleton, show f ∘ e = g from funext he] using (s e {f}).symm

theorem pair (f g a b : Bit)
    (h : ∀ y, Fintype.card {x // (f x, g x) = y} = Fintype.card {x // (a x, b x) = y}) :
    p.value ({f} ∪ {g}) = p.value ({a} ∪ {b}) := by
  obtain ⟨e, he⟩ := exists_rowPerm (fun x => (f x, g x)) (fun x => (a x, b x)) h
  have hf : f ∘ e = a := funext (fun x => congrArg Prod.fst (he x))
  have hg : g ∘ e = b := funext (fun x => congrArg Prod.snd (he x))
  simpa only [Set.image_union, Set.image_singleton, hf, hg] using (s e ({f} ∪ {g})).symm

theorem cond (f g a b : Bit)
    (h : ∀ y, Fintype.card {x // (f x, g x) = y} = Fintype.card {x // (a x, b x) = y}) :
    p.gain {f} {g} = p.gain {a} {b} := by
  obtain ⟨e, he⟩ := exists_rowPerm (fun x => (f x, g x)) (fun x => (a x, b x)) h
  have hf : f ∘ e = a := funext (fun x => congrArg Prod.fst (he x))
  have hg : g ∘ e = b := funext (fun x => congrArg Prod.snd (he x))
  simpa only [Rank.gain, Set.image_union, Set.image_singleton, hf, hg] using
    congrArg₂ (· - ·) (s e ({f} ∪ {g})).symm (s e {g}).symm

theorem cmi (f g w a b c : Bit)
    (h : ∀ y, Fintype.card {x // (f x, g x, w x) = y} =
      Fintype.card {x // (a x, b x, c x) = y}) :
    p.cmi {f} {g} {w} = p.cmi {a} {b} {c} := by
  obtain ⟨e, he⟩ := exists_rowPerm (fun x => (f x, g x, w x)) (fun x => (a x, b x, c x)) h
  have hf : f ∘ e = a := funext (fun x => congrArg Prod.fst (he x))
  have hg : g ∘ e = b := funext (fun x => congrArg (fun t => t.2.1) (he x))
  have hw : w ∘ e = c := funext (fun x => congrArg (fun t => t.2.2) (he x))
  unfold Rank.cmi Rank.gain
  conv_lhs =>
    rw [← s e ({f} ∪ {w}), ← s e {w}, ← s e ({g} ∪ {w}), ← s e ({f} ∪ {g} ∪ {w})]
  simp only [Set.image_union, Set.image_singleton, hf, hg, hw]

end Symmetric

/-- Expected marginal rank and defect of additivity. -/
def marginal (p : Rank Bit) := p.value {x₁}
def defect (p : Rank Bit) := 6 * marginal p - p.value six

namespace Symmetric

variable {p : Rank Bit} (s : Symmetric p)

include s

theorem second_bit : p.value {x₂} = marginal p := by
  apply s.single _ x₁
  rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide

theorem third_bit : p.value {x₃} = marginal p := by
  apply s.single _ x₁
  rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide

theorem fourth_bit : p.value {x₄} = marginal p := by
  apply s.single _ x₁
  rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide

theorem fifth_bit : p.value {x₅} = marginal p := by
  apply s.single _ x₁
  rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide

theorem sixth_bit : p.value {x₆} = marginal p := by
  apply s.single _ x₁
  rintro (_|_) <;> rw [Fintype.card_subtype, Fintype.card_subtype] <;> decide

theorem first_le : p.value first ≤ 2 * marginal p := by
  exact (p.subadd {x₁} {x₂}).trans (by rw [s.second_bit]; unfold marginal; linarith)

theorem second_le : p.value second ≤ 2 * marginal p := by
  exact (p.subadd {x₃} {x₄}).trans (by rw [s.third_bit, s.fourth_bit]; linarith)

theorem third_le : p.value third ≤ 2 * marginal p := by
  exact (p.subadd {x₅} {x₆}).trans (by rw [s.fifth_bit, s.sixth_bit]; linarith)

theorem four_le : p.value four ≤ 4 * marginal p := by
  exact (p.subadd first second).trans (by linarith [s.first_le, s.second_le])

theorem defect_nonneg : 0 ≤ defect p := by
  unfold defect six
  linarith [p.subadd four third, s.four_le, s.third_le]

theorem info_pair : p.info first second ≤ defect p := by
  unfold Rank.info defect six four
  linarith [p.subadd (first ∪ second) third, s.first_le, s.second_le, s.third_le]

theorem info_pair_rest : p.info second (third ∪ first) ≤ defect p := by
  unfold Rank.info defect six four
  rw [show second ∪ (third ∪ first) = first ∪ second ∪ third by ac_rfl]
  linarith [p.subadd third first, s.first_le, s.second_le, s.third_le]

theorem info_new : p.info {x₅} four ≤ defect p := by
  unfold Rank.info defect six third
  rw [show four ∪ ({x₅} ∪ {x₆}) = ({x₅} ∪ four) ∪ {x₆} by ac_rfl]
  linarith [p.subadd ({x₅} ∪ four) {x₆}, s.fifth_bit, s.sixth_bit, s.four_le]

end Symmetric

end QGCT.LinearRank
