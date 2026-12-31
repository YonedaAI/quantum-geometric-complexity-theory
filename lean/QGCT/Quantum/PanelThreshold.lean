module

public import QGCT.Quantum.PanelCount

/-!
# Reusing the binary count for many monotone thresholds

The low-to-high comparison carries one bit recording the result so
far. The next gate is AND or OR according to the corresponding bit
of the fixed threshold.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

variable {n : ℕ} {s : Set (BooleanFunction n)}
  {f g h : BooleanFunction n} {l : List (BooleanFunction n)}

def update (a : ℕ) (f b : BooleanFunction n) : BooleanFunction n :=
  if a%2=0 then fun x => f x || b x else fun x => f x && b x

def compareWith (a : ℕ) (b : BooleanFunction n) (l : List (BooleanFunction n)) :=
  fun x => decide (2*a+1 ≤ 2*value l x + (b x).toNat)

lemma compare_cons (a : ℕ) (b f : BooleanFunction n) (l) :
    compareWith a b (f::l) = compareWith (a/2) (update a f b) l := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [compareWith,value,update]
  split <;> simp
  all_goals cases f x <;> cases b x <;> simp <;> omega

lemma compare_cost (hl : pool l ⊆ s) (a : ℕ) (hb : f ∈ s) :
    Synthesis interpretation s {compareWith a f l} (l.length+1) := by
  induction l generalizing a f s with
  | nil =>
    by_cases he : a = 0
    · have h : compareWith a f [] = f := by
        funext x
        simp only [compareWith,he,value]
        cases f x <;> rfl
      rw [h]
      exact (Synthesis.of_mem hb).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
    have h : compareWith a f [] = fun _ => false := by
      funext x
      apply Bool.eq_false_iff.mpr
      simp only [compareWith,value]
      cases f x <;> simp
      omega
    rw [h]
    exact Synthesis.const _
  | cons g l ih =>
    obtain ⟨hg,ht⟩ := split hl
    have h : Synthesis interpretation s {update a g f} 1 := by
      rw [update]
      split
      · exact (Synthesis.of_mem hg).or (Synthesis.of_mem hb)
      exact (Synthesis.of_mem hg).and (Synthesis.of_mem hb)
    rw [compare_cons]
    exact (h.trans (ih (ht.trans Set.subset_union_left) _ (Or.inr rfl))).mono
      Set.Subset.rfl Set.Subset.rfl (by simp [Nat.add_comm])

lemma threshold_cost (hl : pool l ⊆ s) (a : ℕ) :
    Synthesis interpretation s {fun x => decide (a ≤ value l x)} (l.length+2) := by
  have h : (fun x => decide (a ≤ value l x)) = compareWith a (fun _ => true) l := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [compareWith,decide_eq_true_eq,Bool.toNat_true]
    omega
  rw [h]
  exact ((Synthesis.const true).trans (compare_cost (hl.trans Set.subset_union_left)
    a (Or.inr rfl))).mono Set.Subset.rfl Set.Subset.rfl (by omega)

lemma bits_small {t m : ℕ} (he : 2^t ≤ max 1 (2*m)) (hm : 65536 ≤ m) :
    64*(t+2) ≤ m := by
  by_cases h : 16 ≤ t
  · have hh : 128*(t+2) ≤ 2^t := by
      induction t, h using Nat.le_induction with
      | base => decide
      | succ t ht ih => rw [pow_succ];omega
    omega
  omega

theorem shared_thresholds {ι : Type} [Fintype ι] (hc : Fintype.card ι ≤ 64)
    (d : ι → ℕ) (hl : pool l ⊆ s) {m : ℕ} (he : l.length ≤ m) (hm : 65536 ≤ m) :
    Synthesis interpretation s (Set.range fun i x => decide (d i ≤ total l x)) (14*m) := by
  obtain ⟨bits,hb,ht,hr⟩ := encode hl
  have h (i) : Synthesis interpretation (s ∪ pool bits)
      {fun x => decide (d i ≤ total l x)} (bits.length+2) := by
    simp only [← ht]
    exact threshold_cost Set.subset_union_right _
  apply (hr.trans (Synthesis.family _ _ h)).mono Set.Subset.rfl Set.Subset.rfl
  rw [sum_const,card_univ,smul_eq_mul]
  have hh := (Nat.mul_le_mul_right (bits.length+2) hc).trans
    (bits_small (he:=by omega) hm)
  omega

end QGCT.Quantum.Panel
