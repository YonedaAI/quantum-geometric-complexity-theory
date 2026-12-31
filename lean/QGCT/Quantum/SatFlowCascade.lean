module

public import QGCT.Quantum.SatFlowBoundary

/-!
# The edge, formula and entropy tradeoff on every fiber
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

def record (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R : Finset (Pins C)) (x : BitString n) : ↥R → Bool :=
  fun w => observe C e w x

def Frozen (C : Circuit signature L 1) (e : BitString n → BitString L)
    (R P : Finset (Pins C)) (A : Finset (BitString n)) :=
  ∀ w ∈ R, w ∉ P → ∃ c, ∀ x ∈ A, observe C e w x = c

lemma Frozen.freeze (hf : Frozen C e R P A) (w : Pins C) (c : Bool) :
    Frozen C e R (P.erase w) (A.filter fun x => observe C e w x = c) := by
  intro v hv he
  by_cases h : v = w
  · subst v
    exact ⟨c,fun _ hx => (mem_filter.mp hx).2⟩
  obtain ⟨b,hb⟩ := hf v hv (fun h' => he (mem_erase.mpr ⟨h,h'⟩))
  exact ⟨b,fun x hx => hb x (mem_filter.mp hx).1⟩

lemma Frozen.base (hf : Frozen C e R ∅ A) :
    Law (record C e R) A 0 ∧ info (record C e R) A = 0 := by
  have hc (x) (hx : x ∈ A) (y) (hy : y ∈ A) : record C e R x = record C e R y := by
    funext w
    obtain ⟨b,hb⟩ := hf _ w.property (notMem_empty _)
    exact (hb x hx).trans (hb y hy).symm
  have hu : boundary (record C e R) A = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨hx,hy,_,hne⟩ := mem_boundary.mp hz
    exact hne (hc _ hx _ hy)
  exact ⟨by simp [Law,hu],info_zero hc⟩

lemma halves (A : Finset (BitString n)) (f : BitString n → Bool) :
    (A.filter fun x => f x = true) ∪ (A.filter fun x => f x = false) = A := by
  ext x
  cases h : f x <;> simp [h]

/-- Split a fiber at the earliest nonfrozen observation. The remaining
circuit cost is shared by the two children of the split. -/
theorem cascade (hp : Projection e) (hs : P ⊆ R) (hf : Frozen C e R P A) :
    Law (record C e R) A (∑ w ∈ P, cost C e R w) ∧
    info (record C e R) A ≤ P.card * A.card := by
  induction P using Finset.strongInductionOn generalizing A with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with he | hn
    · subst P
      obtain ⟨h₀,h₁⟩ := hf.base
      exact ⟨by simpa using h₀,by simp [h₁]⟩
    obtain ⟨v,hv,hl⟩ := exists_min_image P Wire.rank hn
    let B := A.filter fun x => observe C e v x = true
    let T := A.filter fun x => observe C e v x = false
    have he : B ∪ T = A := halves _ _
    have hd : Disjoint B T := by
      refine disjoint_left.mpr fun x hx hy => ?_
      exact Bool.false_ne_true ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2)
    have ht (x) (hx : x ∈ B) (y) (hy : y ∈ T) :
        record C e R x ≠ record C e R y := by
      intro eq
      have hxy : observe C e v x = observe C e v y := congrFun eq ⟨v,hs hv⟩
      rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2] at hxy
      contradiction
    have hlt (w) (hw : w ∈ R) (hwv : w.rank < v.rank) :
        ∃ c, ∀ x ∈ A, observe C e w x = c := hf _ hw (fun h => hwv.not_ge (hl _ h))
    have ij (A : Finset (BitString n)) :=
      ih (P.erase v) (erase_ssubset hv) (A:=A) ((erase_subset _ _).trans hs)
    obtain ⟨hB,hsB⟩ := ij (A:=B) (hf.freeze v true)
    obtain ⟨hT,hsT⟩ := ij (A:=T) (hf.freeze v false)
    constructor
    · rw [← he,← sum_erase_add _ _ hv]
      exact law_split hd ht hB hT (edges_split hp hlt)
    rw [← he,info_split hd ht,card_union_of_disjoint hd]
    have hc : P.card = (P.erase v).card+1 := (card_erase_add_one hv).symm
    rw [hc]
    have hb := split_le B.card T.card
    push_cast at hb ⊢
    linarith only [hsB,hsT,hb]

end QGCT.Quantum.SatFlow
