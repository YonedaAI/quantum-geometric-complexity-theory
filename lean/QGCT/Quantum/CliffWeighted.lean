module

public import QGCT.Quantum.CliffExclusion
public import QGCT.Quantum.RidgeClassification

/-!
# The twenty-five to thirty-one weighted chamber bound
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)} {e : ℕ}
    {U V L : Finset (Fin C.size)} {W : Finset (Fin C.size)} {τ : ℕ}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Basin

variable (a : D.Basin k P X Y U V)

include a

lemma ceiling (hr : D.Regular k (8*P) X Y)
    (hk : 100 ≤ k) (hP : 1 ≤ P) (h : D.NoInterlock k X Y)
    (hex : D.ExcludesUniform k P X Y) (he : V.card ≤ D.edges V + 1) :
    25*U.card + (D.incoming k X Y U).card ≤ 31*V.card + (D.outgoing k X Y V).card := by
  by_contra! hbad
  have h₅ : (D.incoming k X Y U).card ≤ U.card :=
    (card_le_card inter_subset_left).trans_eq a.inputs
  by_cases hv : V.card ≤ 4
  · have hf := a.five hr he (by omega)
    have ht := hf.classify hr hk hP hex.pent
    have := hf.five
    have := hf.four
    have := ht.credit
    have := a.no_incoming ht h
    omega
  have hs := a.full_sum
  have h₁ (g : Fin C.size) (_ : g ∈ V) := D.sum_contacts g a.disjoint
  have h₂ : ∑ _ ∈ V, 2 = 2*V.card := by simp [mul_comm]
  have h₃ := sum_le_sum h₁
  have hn : D.origins k X Y U ⊆ D.outgoing k X Y univ := by
    have h₄ : D.incoming k X Y U ⊆ D.origins k X Y U := inter_subset_left
    exact (eq_of_subset_of_card_le h₄ (by rw [a.inputs];omega)).ge.trans inter_subset_right
  have h₄ : D.Six k P X Y (D.origins k X Y U) U V (D.boundarySet k X Y U V) := by
    refine ⟨⟨⟨a,by omega,by omega,by omega,?_⟩,rfl,rfl⟩,by omega,by omega,?_,h⟩
    · intro g hg
      refine eq_of_le_of_not_lt (h₁ g hg) ?_
      intro h'
      have := sum_lt_sum h₁ ⟨_,hg,h'⟩
      omega
    rw [sdiff_eq_empty_iff_subset.mpr hn,card_empty]
    omega
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := h₄.triple hr hk hP hex
  have hp : 0 < (D.outgoing k X Y V).card := card_pos.mpr
    ⟨_,mem_filter.mpr ⟨q.label,_,q.last,q.clear q.last,q.exit_uses⟩⟩
  omega

theorem cliff (hr : D.Regular k (8*P) X Y)
    (hk : 100 ≤ k) (hP : 1 ≤ P) (h : D.NoInterlock k X Y)
    (hex : D.ExcludesUniform k P X Y) :
    25*U.card + (D.incoming k X Y U).card ≤ 31*V.card + (D.outgoing k X Y V).card := by
  induction V using Finset.strongInductionOn generalizing U with
  | _ V ih =>
    rcases D.edges_or_split V with he|⟨W,hw,hn,hh⟩
    · exact a.ceiling hr hk hP h hex he
    obtain ⟨L,hL,h₁,h₂⟩ := a.split hh hw.1
    have h₃ : V \ W ⊂ V := by
      obtain ⟨g,hg⟩ := hn
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hw.1 hg))).2 hg⟩
    have h₄ := ih W hw h₁
    have h₅ := ih _ h₃ h₂
    have := card_sdiff_add_card_eq_card hw.1
    have := card_sdiff_add_card_eq_card hL
    have := D.incoming_split k X Y U L
    have := a.outgoing_split hw.1
    omega

end Basin

/-- The six-leaf and five-leaf classifications give a weighted improvement
for the whole live circuit. -/
theorem Escapes.cliff (a : D.Escapes k P X Y τ) (b : D.ClearQuads k P X Y)
    (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (h : D.NoInterlock k X Y) (hex : D.ExcludesUniform k P X Y) :
    118*(D.selected k X Y).card ≤ 31*D.live.card + 87*(D.singles k X Y).card +
      31*(D.heavy k).card + 31*(D.rim k X Y τ).card + 31 := by
  have e := a.basin b
  have h₁ := e.balance
  have h₂ := a.outer
  have h₃ := e.cliff hr hk hP h hex
  have h₄ := a.double_count
  have h₅ : (D.doubles k X Y).card + (D.singles k X Y).card =
      (D.selected k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₆ : (D.exterior k X Y τ).card + (D.chamber k X Y τ).card =
      (D.rest k X Y).card := card_sdiff_add_card_eq_card (D.chamber_sub _ _ _ _)
  have h₇ : (D.trapped k X Y τ).card + (D.leaving k X Y τ).card =
      (D.frontline k X Y).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have h₈ : (D.rest k X Y).card + (D.frontline k X Y).card =
      D.live.card := card_sdiff_add_card_eq_card (D.front_sub _ _ _)
  have h₉ : (D.trapped k X Y τ).card ≤ (D.doubles k X Y).card :=
    e.inputs.ge.trans (card_le_card Basin.origins_sub)
  omega

end QGCT.Quantum.Residual.Frame
