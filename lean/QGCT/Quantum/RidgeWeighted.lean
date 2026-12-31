module

public import QGCT.Quantum.RidgeTerminal
public import QGCT.Quantum.CrestWide

/-!
# Charging paired components to destinations of their exiting labels
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h : Fin C.size} {b : Bool} {Y Z : Finset (Fin C.size)} {e : ℕ}
    {U V L M : Finset (Fin C.size)} {W : Finset (Fin C.size)} {τ : ℕ}

open scoped Classical

/-- A chamber in which all contact slots are filled by the indicated
direct leaves and internal gates. -/
structure Bowl (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y U V : Finset (Fin C.size)) : Prop extends D.Basin k P X Y U V where
  minimum : 4 ≤ V.card
  maximum : V.card ≤ 5
  width : U.card = V.card + 1
  filled : ∀ g ∈ V, (D.contacts U g).card + (D.contacts V g).card = 2

/-- A saturated group of five distinct input readers and four non-direct
sites. There are exactly three contacts within V. -/
structure Five (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y U V : Finset (Fin C.size)) : Prop extends D.Bowl k P X Y U V where
  five : U.card = 5
  four : V.card = 4
  three : D.edges V = 3

namespace Basin

variable (a : D.Basin k P X Y U V)
include a

lemma five (hr : D.Regular k (8*P) X Y) (he : V.card ≤ D.edges V + 1)
    (h : 36*V.card < 29*U.card + (D.incoming k X Y U).card) :
    D.Five k P X Y U V := by
  have hs := a.full_sum
  have h₁ (g : Fin C.size) (_ : g ∈ V) := D.sum_contacts g a.disjoint
  have h₂ : ∑ _ ∈ V, 2 = 2*V.card := by simp [mul_comm]
  have h₃ := sum_le_sum h₁
  have h₄ := a.ratio (fun e => e.impossible hr)
  have h₅ : (D.incoming k X Y U).card ≤ U.card :=
    (card_le_card inter_subset_left).trans_eq a.inputs
  refine ⟨⟨a,by omega,by omega,by omega,?_⟩,by omega,by omega,by omega⟩
  intro g hg
  refine eq_of_le_of_not_lt (h₁ g hg) ?_
  intro hn
  have := sum_lt_sum h₁ ⟨_,hg,hn⟩
  omega

theorem linked (hr : D.Regular k (8*P) X Y) (h : D.NoInterlock k X Y)
    (hZ : ∀ {L M}, D.Five k P X Y L M → Disjoint M Z → D.TerminalPair k X Y L M) :
    29*U.card + (D.incoming k X Y U).card ≤
      36*V.card + (D.outgoing k X Y V).card + 6*(V ∩ Z).card := by
  induction V using Finset.strongInductionOn generalizing U with
  | _ V ih =>
    rcases D.edges_or_split V with he|⟨W,hw,hn,hh⟩
    · by_contra! hv
      have hf := a.five hr he (by omega)
      have h₁ := hf.five
      have h₂ := hf.four
      have h₃ : (D.incoming k X Y U).card ≤ U.card :=
        (card_le_card inter_subset_left).trans_eq a.inputs
      have hz : (V ∩ Z).card = 0 := by omega
      have ht := hZ hf (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hz))
      have := ht.credit
      have := a.no_incoming ht h
      omega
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
    have hd : Disjoint (W ∩ Z) ((V \ W) ∩ Z) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp (mem_inter.mp h').1).2 (mem_inter.mp h).1
    have hh : (W ∩ Z).card + ((V \ W) ∩ Z).card ≤ (V ∩ Z).card := by
      rw [← card_union_of_disjoint hd]
      exact card_le_card (union_subset (inter_subset_inter hw.1 le_rfl)
        (inter_subset_inter sdiff_subset le_rfl))
    omega

end Basin

/-- Every set meeting all exceptional five-leaf groups carries a numerical
penalty of six per site in the integer inequality. -/
theorem Escapes.linked (a : D.Escapes k P X Y τ) (b : D.ClearQuads k P X Y)
    (hr : D.Regular k (8*P) X Y) (h : D.NoInterlock k X Y)
    (hZ : ∀ {L M}, D.Five k P X Y L M → Disjoint M Z → D.TerminalPair k X Y L M) :
    137*(D.selected k X Y).card ≤ 36*D.live.card + 101*(D.singles k X Y).card +
      36*(D.heavy k).card + 36*(D.rim k X Y τ).card + 6*Z.card + 36 := by
  have e := a.basin b
  have h₁ := e.balance
  have h₂ := a.outer
  have h₃ := e.linked hr h hZ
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
  have h₀ : (D.chamber k X Y τ ∩ Z).card ≤ Z.card := card_le_card inter_subset_right
  omega

end QGCT.Quantum.Residual.Frame
