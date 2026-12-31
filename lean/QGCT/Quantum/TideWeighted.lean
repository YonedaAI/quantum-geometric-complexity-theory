module

public import QGCT.Quantum.TideTerminal

/-!
# Every trapped component pays at least five sixths of its readers
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k e P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {w : Wire n C.size} {c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical


variable {ρ : Fin n → Fin n} {τ : ℕ}

lemma Five.impossible_paired (a : D.Five k P X Y U V)
    (ht : D.TerminalPair k X Y U V) (h : D.NoPaired k 9 ρ X Y)
    (hρ : Function.Injective ρ) : False := by
  obtain ⟨hu,hv,hc,v,hv',hm,j,hj,he,hs⟩ := ht
  let S := D.origins k X Y U
  have hf : D.FullBasin k P X Y S U V (D.boundarySet k X Y U V) :=
    ⟨a.toBasin,a.width,a.filled,fun h => hc _ h,rfl,rfl⟩
  have hn : j ∉ S := by
    intro h
    obtain ⟨g,hg,hg'⟩ := hf.represented h
    exact (hf.early hm hg).not_ge (exit_lt (he hg')).le
  have ht : 1 < S.card := by rw [hf.total,a.five];decide
  obtain ⟨i,hi,r,hr,ne⟩ := one_lt_card.mp ht
  have hsize : (U ∪ V).card ≤ 9 := (card_union_le _ _).trans (by omega)
  by_cases hi' : j = ρ i
  · exact hf.paired_impossible h hsize hr hj hn
      (fun e => ne (hρ (hi'.symm.trans e))) hv' he hs
  exact hf.paired_impossible h hsize hi hj hn hi' hv' he hs

theorem Basin.tide (a : D.Basin k P X Y U V)
    (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (hex : D.ExcludesPent k P X Y) (hp : D.NoPaired k 9 ρ X Y) (hρ : Function.Injective ρ) :
    5*U.card ≤ 6*V.card := by
  induction V using Finset.strongInductionOn generalizing U with
  | _ V ih =>
    rcases D.edges_or_split V with he|⟨W,hw,hn,hh⟩
    · by_contra! hbad
      have hs := a.full_sum
      have h₁ (g : Fin C.size) (_ : g ∈ V) := D.sum_contacts g a.disjoint
      have h₂ : ∑ _ ∈ V, 2 = 2*V.card := by simp [mul_comm]
      have h₃ := sum_le_sum h₁
      have hf := a.five hr he (by omega)
      exact hf.impossible_paired (hf.classify hr hk hP hex) hp hρ
    obtain ⟨L,hL,h₁,h₂⟩ := a.split hh hw.1
    have h₃ : V \ W ⊂ V := by
      obtain ⟨g,hg⟩ := hn
      exact ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (hw.1 hg))).2 hg⟩
    have h₄ := ih W hw h₁
    have h₅ := ih _ h₃ h₂
    have := card_sdiff_add_card_eq_card hw.1
    have := card_sdiff_add_card_eq_card hL
    omega

/-- Count the whole live circuit with unrestricted fanout. -/
theorem Escapes.tide (a : D.Escapes k P X Y τ) (b : D.ClearQuads k P X Y)
    (hr : D.Regular k (8*P) X Y) (hk : 100 ≤ k) (hP : 1 ≤ P)
    (hex : D.ExcludesPent k P X Y) (hp : D.NoPaired k 9 ρ X Y) (hρ : Function.Injective ρ) :
    23*(D.selected k X Y).card ≤ 6*D.live.card + 17*(D.singles k X Y).card +
      6*(D.heavy k).card + 6*(D.rim k X Y τ).card + 6 := by
  have e := a.basin b
  have h₂ := a.outer
  have h₃ := e.tide hr hk hP hex hp hρ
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
