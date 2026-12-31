module

public import QGCT.Quantum.RidgeLift
public import QGCT.Quantum.TowerSend

/-!
# Selecting pivots with a second fresh arc
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m k t d l : ℕ} {J : Type} {D E X W B H F : Finset (Fin m)}
    {p a b u v q : Fin m} {L S T : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {z x y : BitString (m*m)}
    {π : BitString (m*m) → Prop} {μ : Fin (m*m) → Fin (m*m)}
    {M : Fin (m*m) → Finset (Fin (m*m))} {U : Fin (m*m) → Finset (Fin m)}

open scoped Classical

/-- Asking for both the pivot and its companion to avoid D. The two
arcs may share an endpoint with each other. -/
def PairOffers (L : Finset (Fin (m*m))) (μ : Fin (m*m) → Fin (m*m))
    (U : Fin (m*m) → Finset (Fin m)) (B : Finset (Fin m)) (k : ℕ) :=
  ∀ D : Finset (Fin m), D.card ≤ k →
    ∃ u w : Fin m, u ∉ D ∧ w ∉ D ∧ u ≠ w ∧ edge u w ∈ L ∧
      μ (edge u w) ∈ eligible D ∧ ∀ a ∈ U (edge u w), a ∈ D → a ∈ B

lemma fresh_pair (hl : L ⊆ arcInputs m) (hm : L.image μ ⊆ arcInputs m)
    (hi : Set.InjOn μ ↑L) (hc : 4*D.card*m < L.card) :
    ∃ u w : Fin m, u ∉ D ∧ w ∉ D ∧ u ≠ w ∧ edge u w ∈ L ∧ μ (edge u w) ∈ eligible D := by
  let T := L.filter fun i => μ i ∈ eligible D
  have h := Frame.loss hm D
  rw [card_image_of_injOn hi] at h
  have h₁ : (L.image μ ∩ eligible D).card ≤ T.card := by
    refine le_trans (card_le_card ?_) (card_image_le (f:=μ) (s:=T))
    intro j hj
    obtain ⟨hs,ht⟩ := mem_inter.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hi,ht⟩,rfl⟩
  have h₂ : 2*D.card*m < T.card := by
    rw [show 4*D.card*m = 2*D.card*m+2*D.card*m by ring] at hc
    omega
  obtain ⟨u,w,h₁,h₂,h₃,h₄⟩ := Access.fresh_arc ((filter_subset _ _).trans hl) h₂
  exact ⟨u,w,h₁,h₂,h₃,mem_filter.mp h₄⟩

private lemma plentiful (hl : L ⊆ arcInputs m) (hm : L.image μ ⊆ arcInputs m)
    (hi : Set.InjOn μ ↑L)
    (hb : count (2*k) (t+1)*m < L.card)
    (hn : ¬ PairOffers L μ U ∅ k) :
    ∃ a, count (2*k) t*m < (L.filter fun i => a ∈ U i).card := by
  unfold PairOffers at hn
  obtain ⟨D,hd,hn⟩ := not_forall.mp hn |>.imp fun _ h => Classical.not_imp.mp h
  by_contra! hp
  let F (a : Fin m) := L.filter fun i => a ∈ U i
  have hc : (D.biUnion F).card ≤ k * (count (2*k) t*m) :=
    (Scope.Masking.Anchors.union_cost (fun a _ => hp a)).trans (Nat.mul_le_mul_right _ hd)
  have h : 4*D.card*m < (L \ D.biUnion F).card := by
    have h₁ : L.card ≤ (L \ D.biUnion F).card + (D.biUnion F).card := card_le_card_sdiff_add_card
    have h₂ := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 4 hd)
    rw [count] at hb
    linarith only [hb,h₁,h₂,hc,Nat.zero_le (k*count (2*k) t*m)]
  obtain ⟨u,w,hu,hw,ne,he,he'⟩ := fresh_pair (sdiff_subset.trans hl)
    ((image_mono _ sdiff_subset).trans hm) (hi.mono sdiff_subset) h
  obtain ⟨he,hq⟩ := mem_sdiff.mp he
  exact hn ⟨u,w,hu,hw,ne,he,he',fun a ha hD =>
    (hq (mem_biUnion.mpr ⟨a,hD,mem_filter.mpr ⟨he,ha⟩⟩)).elim⟩

theorem paired_supply (hl : L ⊆ arcInputs m) (hm : L.image μ ⊆ arcInputs m)
    (hi : Set.InjOn μ ↑L) (hs : ∀ i ∈ L, (U i).card ≤ t)
    (hb : count (2*k) t*m < L.card) : ∃ B, B.card ≤ t ∧ PairOffers L μ U B k := by
  induction t generalizing L U with
  | zero =>
    refine ⟨∅,le_rfl,?_⟩
    intro D hd
    have h : 4*D.card*m < L.card := by
      rw [count,← mul_assoc] at hb
      exact lt_of_le_of_lt (Nat.mul_le_mul_right m (Nat.mul_le_mul_left 4 hd)) hb
    obtain ⟨u,w,hu,hw,ne,he,hf⟩ := fresh_pair hl hm hi h
    refine ⟨u,w,hu,hw,ne,he,hf,?_⟩
    exact fun a ha => ((card_pos.mpr ⟨a,ha⟩).not_ge (hs _ he)).elim
  | succ t ih =>
    by_cases hn : PairOffers L μ U ∅ k
    · exact ⟨∅,by simp,hn⟩
    obtain ⟨a,ha⟩ := plentiful hl hm hi hb hn
    let F := L.filter fun i => a ∈ U i
    have hF : F ⊆ L := filter_subset _ _
    have hu (i) (hi : i ∈ F) : ((U i).erase a).card ≤ t := by
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      rw [card_erase_of_mem h]
      have := hs _ hi
      omega
    obtain ⟨B,hB,hq⟩ := ih (U:=fun i => (U i).erase a) (hF.trans hl)
      ((image_mono _ hF).trans hm) (hi.mono hF) hu ha
    refine ⟨insert a B,(card_insert_le _ _).trans (Nat.add_le_add_right hB 1),?_⟩
    intro D hd
    obtain ⟨u,w,h₁,h₂,ne,he,h₃,hf⟩ := hq D hd
    refine ⟨u,w,h₁,h₂,ne,(mem_filter.mp he).1,h₃,?_⟩
    intro r hr hD
    by_cases h : r = a
    · exact mem_insert.mpr (Or.inl h)
    exact mem_insert_of_mem (hf _ (mem_erase.mpr ⟨h,hr⟩) hD)

end QGCT.Quantum.Residual.Tower
