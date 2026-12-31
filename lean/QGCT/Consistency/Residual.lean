module

public import QGCT.Consistency.Exit

/-!
# Cost of the residual output

The two units associated to the final output cover its missing
consumer and possibly one selected exit. Summing over wires gives
a bound even if some of the other primary inputs are never read.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}


theorem minimize (hf : f ∈ Span (basis n) D) :
    ∃ T ⊆ D, Essential (basis n) T f := by
  let candidates := D.powerset.filter fun T => f ∈ Span (basis n) T
  have hd : D ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hf⟩
  obtain ⟨T,ht,hm⟩ := exists_min_image candidates Finset.card ⟨_,hd⟩
  obtain ⟨ht,hf⟩ := mem_filter.mp ht
  have h := mem_powerset.mp ht
  refine ⟨T,h,hf,fun R hr hf' => ?_⟩
  have he := hm R (mem_filter.mpr ⟨mem_powerset.mpr (hr.trans h),hf'⟩)
  exact (eq_of_subset_of_card_le hr he).ge

theorem baseline (hD : Essential (basis n) D f) (hh : Pairs f A)
    (hs : 2 ≤ A.card) (v : Bit n) (hv : v ∈ wires A D) :
    f = v ∨ 1 ≤ (reads D v).card := by
  by_cases he : f = v
  · exact Or.inl he
  right
  apply card_pos.mpr
  rcases mem_union.mp hv with h|h
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (origin _ _ _).exits hD.generates he (hh.alive hs hi)
  obtain ⟨g,hg,rfl⟩ := mem_image.mp h
  obtain ⟨b,hb,hu⟩ := hD.used hg he
  exact ⟨b,mem_filter.mpr ⟨hb,hu⟩⟩

theorem residual (hf : f ∈ Span (basis n) D) (hp : Pairs f A) :
    2*A.card ≤ D.card + 2 := by
  by_cases hs : 2 ≤ A.card
  swap
  · omega
  obtain ⟨T,ht,h⟩ := minimize hf
  have he : ∀ i ∈ A, ∃ v ∈ wires A T, Signed f i v ∧ (f = v ∨ 2 ≤ (reads T v).card) :=
    fun _ hi => endpoint h.generates hi (hp.alive hs hi)
  choose! v hv ha hb using he
  let W := wires A T
  let E := A.image v
  have he : E ⊆ W := image_subset_iff.mpr hv
  have hc : E.card = A.card := by
    apply card_image_of_injOn
    intro i hi j hj hv
    exact of_not_not fun hn => (hp i hi j hj hn).distinct (ha i hi) (ha j hj) hv
  have hu (w) (hw : w ∈ W) :
      1 + (if w ∈ E then 1 else 0) ≤ (reads T w).card + (if w ∈ ({f} : Finset (Bit n)) then 2 else 0) := by
    by_cases h₁ : f = w
    · subst w
      simp
      split <;> omega
    have h₂ : w ∉ ({f} : Finset (Bit n)) := by simp [Ne.symm h₁]
    rw [ite_eq_right h₂]
    by_cases h₃ : w ∈ E
    · rw [ite_eq_left h₃]
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h₃
      exact (hb i hi).resolve_left h₁
    rw [ite_eq_right h₃]
    exact (baseline h hp hs w hw).resolve_left h₁
  have hz := sum_le_sum hu
  simp only [sum_add_distrib,sum_ite_mem,inter_eq_right.mpr he,sum_const,smul_eq_mul,
    mul_one,hc] at hz
  have hw : W.card = A.card + T.card := wire_count h A
  have hq := total W T
  have hm := card_le_card (show W ∩ {f} ⊆ ({f} : Finset (Bit n)) from inter_subset_right)
  rw [card_singleton] at hm
  have := card_le_card ht
  omega

end QGCT.Consistency.Pruning
