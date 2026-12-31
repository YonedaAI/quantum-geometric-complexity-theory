module

public import QGCT.Quantum.SatTrailSchedule

/-!
# The first chosen gate is determined by its public history
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrail

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched
open scoped Classical BigOperators

variable {n L M k T : ℕ} {C : Circuit signature L 1} {R : Finset (Pins C)}
    {e : BitString n → BitString L} {w : Pins C}

variable {I : Type} {θ : BitString n → I} {h : BooleanFunction n}
    {W : BitString n → BitString n → ℝ} {p : BitString n → ℝ}

variable {P : Finset (Pins C)}
    {A B U : Finset (BitString n)} {K : Type}

variable {J : Type} {σ : BitString n → J} {t q b s r : ℕ}

open SatConditional

variable {x y : BitString n} {u : Pins C}
    {F T₁ T₂ : BitString n → Finset (Pins C)}

lemma least_input (hp : Projection e) (i : Fin L) (A : Finset (BitString n)) :
    least C e (.input i) A ≤ inputCost e i := by
  obtain ⟨F,hF,hg⟩ := input_formula hp i
  exact Nat.sInf_le (s:=options C e (.input i) A) ⟨F,hF,fun x _ => hg x⟩

lemma input_small (e : BitString n → BitString L) (i : Fin L) : inputCost e i ≤ 1 := by
  unfold inputCost
  split <;> omega

lemma Schedule.not_input (hf : Schedule C e R t A F) (hp : Projection e) (ht : 1 ≤ t)
    (hx : x ∈ A) (i : Fin L) : Wire.input i ∉ F x := by
  intro hi
  exact ((hf _ hx _).mp hi).2.not_ge (((least_input hp i _).trans (input_small _ _)).trans ht)

lemma Schedule.positive (hf : Schedule C e R t A F) (hp : Projection e) (ht : 1 ≤ t)
    (hx : x ∈ A) (hw : w ∈ F x) : 0 < w.rank := by
  cases w with
  | input i => exact (hf.not_input hp ht hx _ hw).elim
  | gate i => simp

lemma rank_unique (hw : 0 < w.rank) (he : w.rank = u.rank) : w = u := by
  cases w <;> cases u <;> simp [Fin.ext_iff] at hw he ⊢
  exact he

structure First (C : Circuit signature L 1) (e : BitString n → BitString L)
    (t : ℕ) (A : Finset (BitString n)) (F : BitString n → Finset (Pins C))
    (w : Pins C) : Prop where
  hard : t < least C e w A
  chosen : ∀ x ∈ A, w ∈ F x
  minimal : ∀ x ∈ A, ∀ u ∈ F x, w.rank ≤ u.rank
  positive : 0 < w.rank

lemma first_history (h : ∀ u ∈ P, w.rank ≤ u.rank) :
    history C e A P w x = A :=
  filter_true_of_mem fun _ _ u hu hr => (hr.not_ge (h u hu)).elim

lemma Schedule.first (hf : Schedule C e R t A F) (hp : Projection e) (ht : 1 ≤ t)
    (hn : (A.biUnion F).Nonempty) : ∃ w, First C e t A F w := by
  obtain ⟨w,hw,hm⟩ := exists_min_image _ Wire.rank hn
  obtain ⟨x,hx,hxw⟩ := mem_biUnion.mp hw
  have h (y) (hy : y ∈ A) (u) (hu : u ∈ F y) : w.rank ≤ u.rank :=
    hm _ (mem_biUnion.mpr ⟨y,hy,hu⟩)
  have he (y) (hy : y ∈ A) : localSize C e A (F y) y w = least C e w A := by
    rw [localSize,first_history (h y hy)]
  obtain ⟨hr,hg⟩ := (hf x hx w).mp hxw
  rw [he _ hx] at hg
  exact ⟨w,hg,fun y hy => (hf _ hy _).mpr ⟨hr,(he _ hy).symm ▸ hg⟩,h,hf.positive hp ht hx hxw⟩

lemma First.strict (hw : First C e t A F w) (hx : x ∈ A) (hu : u ∈ (F x).erase w) :
    w.rank < u.rank :=
  (hw.minimal _ hx _ (mem_erase.mp hu).2).lt_of_ne fun he =>
    (mem_erase.mp hu).1 (rank_unique hw.positive he).symm


end QGCT.Quantum.SatTrail
