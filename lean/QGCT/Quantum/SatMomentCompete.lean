module

public import QGCT.Quantum.SatMomentWindow

/-!
# Common deletions and a fixed family of optimal rivals
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatMoment

open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.SatFlow
open QGCT.Quantum QGCT.Quantum.SatNeighbor QGCT.Quantum.SatCorrelation
open QGCT.Quantum.Unbranched SatBlock SatConditional
open scoped Classical BigOperators

variable {n L b c d g h i j k l m p q r s t u w z D H M N R : ℕ}
    {e : BitString n → BitString L} {a : Fin n → Fin L}
    {C : Circuit signature L 1} {P : Finset (Pins C)} {η : ℕ → ℕ}

/-- The competitor can vary with the requested cap. Only the
incumbent may use deletions, fixed once for every cap. -/
def Competes (C : Circuit signature L 1) (e : BitString n → BitString L)
    (r : ℕ) (P : Finset (Pins C)) (R : ℕ) :=
  ∀ (N : ℕ) (B : Circuit signature L 1), Within B e r →
    SatBand.clippedCost C e N P ≤ R * SatBand.clippedCost B e N ∅

lemma ordered_sum {ι : Type} [DecidableEq ι] (f : ι → ℕ) {A B : Finset ι}
    (hcard : A.card ≤ B.card)
    (h : ∀ x ∈ A \ B, ∀ y ∈ B \ A, f x ≤ f y) :
    ∑ x ∈ A, f x ≤ ∑ x ∈ B, f x := by
  have hh : (A \ B).card ≤ (B \ A).card := card_sdiff_le_card_sdiff_iff.mpr hcard
  have hx : A \ (A ∩ B) = A \ B := by ext; simp
  have hy : B \ (A ∩ B) = B \ A := by ext; simp
  rw [← sum_sdiff (inter_subset_left (s₁:=A) (s₂:=B)),
    ← sum_sdiff (inter_subset_right (s₁:=A) (s₂:=B)),hx,hy]
  apply Nat.add_le_add_right
  rcases (A \ B).eq_empty_or_nonempty with ha|ha
  · rw [ha,sum_empty];exact Nat.zero_le _
  obtain ⟨x,hx,hmax⟩ := exists_max_image _ f ha
  refine (sum_le_sum hmax).trans (le_trans ?_ (sum_le_sum (h x hx)))
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hh

theorem surviving_set {ι : Type} [DecidableEq ι] (A : Finset ι) (f : ι → ℕ) (D : ℕ) :
    ∃ P : Finset ι, P ⊆ A ∧ P.card ≤ D ∧
      ∀ (Q : Finset ι), Q.card ≤ D → ∀ η : ℕ → ℕ, Monotone η →
        (∑ w ∈ A \ P, η (f w)) ≤ ∑ w ∈ A \ Q, η (f w) := by
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (Nat.sub_le A.card D)
  have h : (A.powersetCard (A.card-D)).Nonempty :=
    ⟨S,mem_powersetCard.mpr ⟨hS,hs⟩⟩
  obtain ⟨T,hT,hmin⟩ := exists_min_image _ (fun T => ∑ x ∈ T, f x) h
  obtain ⟨ht,ht'⟩ := mem_powersetCard.mp hT
  refine ⟨A \ T,sdiff_subset,?_,?_⟩
  · rw [card_sdiff_of_subset ht,ht']
    omega
  intro Q hQ η hη
  have he : A \ (A \ T) = T := by
    ext x
    simp only [mem_sdiff]
    exact ⟨fun h => by tauto,fun h => ⟨ht h,fun t => t.2 h⟩⟩
  rw [he]
  have hc : T.card ≤ (A \ Q).card := by
    have hu := card_le_card_sdiff_add_card (s:=A) (t:=Q)
    omega
  apply ordered_sum (fun x => η (f x)) hc
  intro x hx y hy
  apply hη
  have h₁ := (mem_sdiff.mp hx).1
  obtain ⟨hy',h₂⟩ := mem_sdiff.mp hy
  have hv : y ∉ T.erase x := fun h => h₂ (mem_of_mem_erase h)
  have hsub : insert y (T.erase x) ⊆ A :=
    insert_subset (mem_sdiff.mp hy').1 ((erase_subset _ _).trans ht)
  have hcard : (insert y (T.erase x)).card = A.card-D := by
    rw [card_insert_of_notMem hv,card_erase_add_one h₁,ht']
  have hu := hmin _ (mem_powersetCard.mpr ⟨hsub,hcard⟩)
  rw [sum_insert hv,← sum_erase_add _ _ h₁] at hu
  omega

/-- Strong adversarial formulation. The incumbent may inspect both
the threshold and the competing circuit before choosing deletions. -/
def Adaptive (C : Circuit signature L 1) (e : BitString n → BitString L)
    (r D R : ℕ) :=
  ∀ (N : ℕ) (B : Circuit signature L 1), Within B e r →
    ∃ P : Finset (Pins C), P.card ≤ D ∧
      SatBand.clippedCost C e N P ≤ R * SatBand.clippedCost B e N ∅

theorem adaptive_iff :
    Adaptive C e r D R ↔
      ∃ P : Finset (Pins C), P ⊆ signals C ∧ P.card ≤ D ∧ Competes C e r P R := by
  constructor
  · intro h
    obtain ⟨P,hP,hd,hmin⟩ := surviving_set (signals C) (fun w => least C e w univ) D
    refine ⟨P,hP,hd,?_⟩
    intro N B hB
    obtain ⟨Q,hQ,hq⟩ := h N B hB
    exact (hmin Q hQ (min N) (fun _ _ h => min_le_min le_rfl h)).trans hq
  rintro ⟨P,_,hd,h⟩ N B hB
  exact ⟨P,hd,h N B hB⟩


variable {F : ℕ → Circuit signature L 1}

/-- One optimal rival at each cap, independent of the incumbent. -/
def Benchmarks (e : BitString n → BitString L) (s : ℕ) (F : ℕ → Circuit signature L 1) :=
  ∀ i : ℕ, Within (F i) e s ∧ ∀ B, Within B e s →
    SatBand.clippedCost (F i) e (64^i) ∅ ≤ SatBand.clippedCost B e (64^i) ∅

lemma benchmarks (ha : ∀ x, e x ∘ a = x) (hs : 0 < s) (hn : s ≤ n) :
    ∃ F : ℕ → Circuit signature L 1, Benchmarks e s F := by
  obtain ⟨C,hC,hg,_⟩ := SatBlock.total ha hs hn
  have h : ∀ i : ℕ, ∃ C, Within C e s ∧ ∀ B, Within B e s →
      SatBand.clippedCost C e (64^i) ∅ ≤ SatBand.clippedCost B e (64^i) ∅ := by
    intro i
    have he : ∃ k : ℕ, ∃ B, Within B e s ∧ SatBand.clippedCost B e (64^i) ∅ = k :=
      ⟨_,C,⟨hC,hg⟩,rfl⟩
    obtain ⟨B,hB,hb⟩ := Nat.find_spec he
    exact ⟨B,hB,fun A hA => hb.trans_le (Nat.find_min' he ⟨A,hA,rfl⟩)⟩
  exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

/-- At most one plus the base-eight logarithm of n requests. The
deleted set may depend on each request independently. -/
def Passes (C : Circuit signature L 1) (e : BitString n → BitString L)
    (F : ℕ → Circuit signature L 1) (D R : ℕ) :=
  ∀ i ≤ Nat.log 8 n, ∃ P : Finset (Pins C), P.card ≤ D ∧
    SatBand.clippedCost C e (64^i) P ≤ R * SatBand.clippedCost (F i) e (64^i) ∅


def Tests (C : Circuit signature L 1) (e : BitString n → BitString L)
    (s : ℕ) (P : Finset (Pins C)) (R : ℕ) :=
  ∀ i ≤ Nat.log 8 n, ∀ B, Within B e s →
    SatBand.clippedCost C e (64^i) P ≤ R * SatBand.clippedCost B e (64^i) ∅

lemma Passes.tests (h : Passes C e F D R) (hf : Benchmarks e s F) :
    ∃ P : Finset (Pins C), P.card ≤ D ∧ Tests C e s P R := by
  obtain ⟨P,_,hp,hmin⟩ := surviving_set (signals C) (fun w => least C e w univ) D
  refine ⟨P,hp,?_⟩
  intro i hi B hB
  obtain ⟨Q,hq,hx⟩ := h i hi
  exact (hmin Q hq (min (64^i)) (fun _ _ h => min_le_min le_rfl h)).trans
    (hx.trans (Nat.mul_le_mul_left _ ((hf i).2 B hB)))

lemma Competes.passes (h : Competes C e s P R) (hd : P.card ≤ D)
    (hf : Benchmarks e s F) : Passes C e F D R :=
  fun i _ => ⟨P,hd,h _ _ (hf i).1⟩


end QGCT.Quantum.SatMoment
