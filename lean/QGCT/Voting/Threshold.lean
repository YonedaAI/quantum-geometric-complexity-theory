module

public import QGCT.Voting.Carry
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Linear-size comparison against a fixed threshold

The induction spends at most nine gates per vote removed. Its source pool
is arbitrary and may contain many additional wires. A constant gate is
allowed at the last step so all thresholds, including impossible ones and
an empty input list, are covered uniformly.
-/

@[expose] public section

namespace QGCT.Voting

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

variable {n L : ℕ}

def threshold (k : ℕ) (fs : List (BooleanFunction n)) : BooleanFunction n :=
  fun x => decide (k ≤ tally fs x)

theorem threshold_halve (k : ℕ) (p : BooleanFunction n) (fs : List (BooleanFunction n)) :
    threshold k (p :: fs) = threshold ((k+1)/2) (halve k p fs) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simpa [threshold] using halve_correct k p fs x 0

theorem threshold_synthesis {S : Pool n} (k : ℕ) (fs : List (BooleanFunction n))
    (hs : wires fs ⊆ S) :
    Synthesis interpretation S {threshold k fs} (9 * (fs.length - 1) + 1) := by
  match fs with
  | [] =>
    exact Synthesis.const (decide (k ≤ 0))
  | [p] =>
    have hp : p ∈ S := hs List.mem_cons_self
    by_cases h₀ : k = 0
    · rw [h₀]
      exact Synthesis.const true
    by_cases h₁ : k = 1
    · have he : threshold k [p] = p := by
        funext x
        cases hx : p x <;> simp [threshold, tally, hx, h₁]
      rw [he]
      exact (Synthesis.of_mem hp).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
    have he : threshold k [p] = fun _ => false := by
      funext x
      cases hx : p x <;> simp [threshold, tally, hx] <;> omega
    rw [he]
    exact Synthesis.const false
  | p :: f :: fs =>
    let ys := halve k p (f :: fs)
    have hl : ys.length ≤ ((f :: fs).length + 2) / 2 := halve_length k p _
    have ht : ys.length < (p :: f :: fs).length := by simp only [List.length_cons] at *; omega
    have h₁ := halve_synthesis k p (f :: fs) (hs List.mem_cons_self)
      (fun _ hy => hs (List.mem_cons_of_mem _ hy))
    have h₂ := threshold_synthesis (S := S ∪ wires ys) ((k+1)/2) ys Set.subset_union_right
    rw [threshold_halve]
    refine (h₁.trans h₂).mono Set.Subset.rfl Set.Subset.rfl ?_
    simp only [List.length_cons] at hl ⊢
    omega
termination_by fs.length
decreasing_by exact ht

theorem tally_sum (fs : List (BooleanFunction n)) (x : BitString n) :
    tally fs x = (fs.map fun f => (f x).toNat).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [tally, ih]

theorem tally_ofFn (v : Fin L → BooleanFunction n) (x : BitString n) :
    tally (List.ofFn v) x = (univ.filter (fun i => v i x = true)).card := by
  rw [tally_sum, List.map_ofFn, List.sum_ofFn]
  have h (i : Fin L) : (v i x).toNat = if v i x = true then 1 else 0 := by
    cases v i x <;> rfl
  simp only [Function.comp_apply, h, sum_boole, Nat.cast_id]

theorem wires_ofFn (v : Fin L → BooleanFunction n) : wires (List.ofFn v) = Set.range v := by
  ext y
  exact List.mem_ofFn

end QGCT.Voting
