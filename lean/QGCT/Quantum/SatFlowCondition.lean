module

public import QGCT.Quantum.SatFlowSAT

/-!
# Conditional transcript entropy and internal Hamming edges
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

variable {I K : Type} [Fintype I] {Z : BitString n → I} {θ : BitString n → K}

def block (Z : BitString n → I) (i : I) :=
  univ.filter fun x => Z x = i

omit [Fintype I] in
@[simp] lemma mem_block {i : I} : x ∈ block Z i ↔ Z x = i := by simp [block]

lemma sum_block (Z : BitString n → I) :
    (∑ i, ((block Z i).card : ℝ)) = 2^n := by
  have h : (univ : Finset (BitString n)).card = ∑ i, (block Z i).card :=
    card_eq_sum_card_fiberwise (f:=Z) fun _ _ => mem_univ _
  rw [card_univ,SatTrace.words] at h
  exact_mod_cast h.symm

/-- Shannon entropy in bits of the transcript given arbitrary finite side information. -/
def conditional (θ : BitString n → K) (Z : BitString n → I) :=
  (∑ i, info θ (block Z i)) / 2^n

lemma conditional_nonneg (θ : BitString n → K) (Z : BitString n → I) :
    0 ≤ conditional θ Z :=
  div_nonneg (sum_nonneg fun _ _ => info_nonneg _ _) (by positivity)

open Real

theorem chain (θ : BitString n → K) (Z : BitString n → I) :
    entropy (fun x => (Z x,θ x)) = entropy Z + conditional θ Z := by
  have hb : (∑ i, (block Z i).card * log (block Z i).card) =
      ∑ x, log (level Z univ x).card := by
    rw [← sum_fiberwise univ Z (fun x => log (level Z univ x).card)]
    refine sum_congr rfl fun i _ => ?_
    change _ = ∑ x ∈ block Z i, _
    have hh (x) (hx : x ∈ block Z i) : level Z univ x = block Z i := by
      rw [level,mem_block.mp hx]
      rfl
    rw [sum_congr rfl (fun x hx => congrArg (fun s : Finset (BitString n) => log s.card) (hh x hx))]
    simp
  have hl : (∑ i, ∑ x ∈ block Z i, log (level θ (block Z i) x).card) =
      ∑ x, log (level (fun y => (Z y,θ y)) univ x).card := by
    rw [← sum_fiberwise univ Z (fun x => log (level (fun y => (Z y,θ y)) univ x).card)]
    refine sum_congr rfl fun i _ => sum_congr rfl fun x hx => ?_
    have hh : level θ (block Z i) x = level (fun y => (Z y,θ y)) univ x := by
      ext y
      simp [level,(mem_filter.mp hx).2]
    rw [hh]
  simp only [entropy,conditional,info,← sum_div,sum_sub_distrib,hb,hl]
  ring

def drift (Z : BitString n → I) : ℝ := (boundary Z univ).card / 2^n

def internal (θ : BitString n → K) (Z : BitString n → I) : ℝ :=
  (∑ i, ((boundary θ (block Z i)).card:ℝ)) / 2^n

lemma internal_nonneg (θ : BitString n → K) (Z : BitString n → I) :
    0 ≤ internal θ Z := by unfold internal; positivity

lemma drift_split (θ : BitString n → K) (Z : BitString n → I) :
    drift θ ≤ drift Z + internal θ Z := by
  have hs : boundary θ univ ⊆ boundary Z univ ∪ univ.biUnion
      (fun i => boundary θ (block Z i)) := by
    intro z hz
    obtain ⟨hx,hy,hd,hne⟩ := mem_boundary.mp hz
    by_cases h : Z z.1 = Z z.2
    · refine mem_union_right _ (mem_biUnion.mpr ⟨Z z.1,mem_univ _,?_⟩)
      exact mem_boundary.mpr ⟨mem_block.mpr rfl,mem_block.mpr h.symm,hd,hne⟩
    exact mem_union_left _ (mem_boundary.mpr ⟨hx,hy,hd,h⟩)
  have h := (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  unfold drift internal
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

end QGCT.Quantum.SatFlow
