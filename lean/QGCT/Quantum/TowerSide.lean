module

public import QGCT.Quantum.TowerLift

/-!
# Allowing arbitrary side vertices under a promise
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m k d : ℕ} {J : Type} {D E X W B H F : Finset (Fin m)}
    {p a b u q : Fin m} {S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {U : Fin (m*m) → Finset (Fin m)} {z x y : BitString (m*m)}
    {π : BitString (m*m) → Prop}

open scoped Classical

lemma spans_off {G H : Graph m} (hm : 1 < E.card)
    (hh : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (G a b ↔ H a b)) :
    Spans E G ↔ Spans E H := by
  have h : (E : Set (Fin m)).Nontrivial := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hm
    exact ⟨x,hx,y,hy,ne⟩
  apply exists_congr
  intro ρ
  apply and_congr_right
  intro hρ
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  exact hh i hi _ ((mem_cyclesOn.mp hρ).1.1.mapsTo hi)
    ((mem_cyclesOn.mp hρ).1.apply_ne h hi).symm

lemma flex_mono (he : E ∪ B ⊆ D ∪ W) (hf : F ⊆ H) :
    flexibleSet E B F ⊆ flexibleSet D W H :=
  union_subset_union (internal_mono he) (image_mono _ hf)

lemma Lift.add (h : Lift π B F k) (hq : q ∉ B)
    (hm : k+B.card ≤ m) (hk : d+2 ≤ k) : Lift π (insert q B) F d := by
  intro E he hd p hp r
  have hq' : q ∉ E := disjoint_right.mp hd (mem_insert_self _ _)
  obtain ⟨w,hw⟩ := Paired.spare (D:=insert q E ∪ B) (by
    have := card_union_le (insert q E) B
    rw [card_insert_of_notMem hq'] at this
    omega)
  obtain ⟨hw,hw'⟩ := notMem_union.mp hw
  let D := insert w (insert q E)
  have hcard : D.card = E.card+1+1 := by
    unfold D;rw [card_insert_of_notMem hw,card_insert_of_notMem hq']
  have he' : Disjoint E B := hd.mono_right (subset_insert _ _)
  have hsub : E ⊆ D := (subset_insert _ _).trans (subset_insert _ _)
  obtain ⟨z,hz⟩ := h D (by omega) (by simp [D,hw',hq,he']) p (hsub hp) (fun j => j=q)
  let G := addPoint E E (restore p r (fun _ => false)) p q w (fun _ => false)
  let y := fun i => decide (G (pair i).1 (pair i).2)
  let u := mix (internal D) y z
  refine ⟨u,?_⟩
  intro x hx
  have hs : flexibleSet E (insert q B) F ⊆ flexibleSet D B F :=
    flex_mono (by unfold D;intro i hi;simp at *;tauto) le_rfl
  have hvar : Varies x z (flexibleSet D B F) := by
    intro i hi
    have hn : i ∉ internal D := fun h =>
      hi (mem_union_left _ (internal_mono subset_union_left h))
    exact (hx i (fun e => hi (hs e))).trans (by simp [u,mix,hn])
  obtain ⟨px,heq⟩ := hz x hvar
  refine ⟨px,heq.trans ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [result,result,decide_eq_true_eq,decide_eq_true_eq,← accept_point (x:=x) hp hq' hw le_rfl]
  apply spans_off (by omega)
  intro i hi j hj hne
  by_cases he : i = w ∨ j = w
  · have hW : w ∉ E ∪ insert q B := by simp at hw; simp [hw,hw']
    have hn : edge i j ∉ flexibleSet E (insert q B) F := by
      have h₁ : edge i j ∉ internal (E ∪ insert q B) := by
        rw [internal_iff];grind
      have h₂ : edge i j ∈ arcInputs m := by simp [arcInputs,edge,hne]
      exact notMem_union.mpr ⟨h₁,disjoint_right.mp loop_free h₂⟩
    have hfix : x (edge i j) = true ↔ G i j := by
      rw [hx _ hn]
      simp [u,mix,internal_iff,hi,hj,y]
    simp only [D,mem_insert] at hi hj hw
    unfold G addPoint restore at hfix
    unfold addPoint restore
    grind
  simp only [D,mem_insert] at hi hj hw
  unfold addPoint restore
  grind

theorem Lift.enlarge (h : Lift π B F k) (hB : B ⊆ W) (hk : d+2*W.card ≤ k)
    (hm : k+W.card ≤ m) : Lift π W F d := by
  suffices ∀ (U : Finset (Fin m)), Disjoint U B → ∀ d, d+2*U.card ≤ k →
      k+B.card+U.card ≤ m → Lift π (U ∪ B) F d by
    have e := card_sdiff_add_card_eq_card hB
    simpa only [sdiff_union_of_subset hB] using this (W \ B) sdiff_disjoint d (by omega) (by omega)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ r hr _
    rw [empty_union]
    exact fun E he => h E (by omega)
  | @insert q U hq ih =>
    intro hd r hr hn
    have hq' : q ∉ B := disjoint_left.mp hd (mem_insert_self _ _)
    rw [card_insert_of_notMem hq] at hr hn
    rw [insert_union]
    exact (ih (hd.mono_left (subset_insert _ _)) (r+2) (by omega) (by omega)).add
      (notMem_union.mpr ⟨hq,hq'⟩) (by have := card_union_le U B;omega) le_rfl

end QGCT.Quantum.Residual.Tower
