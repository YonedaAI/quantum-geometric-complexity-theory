module

public import QGCT.Quantum.SatTraceBudget

/-!
# Shared Boolean lower bounds beyond decomposability
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {N : Type} {C : NNF (Fin (width p)) N}
    {v l r : N} {z : Wire n k}

variable {Z : Finset (Fin (width p))} {a : N → ℕ}

lemma Budget.descend (hb : Budget C Z a) (hd : 3*d ≤ n) (hn : 2 ≤ n)
    (h₀ : ((scope p C v ∩ S) \ pull p Z).card + a v ≤ m)
    (hv : value p C v (trace p x) = true) :
    Route p C d (m+Z.card) x v S := by
  induction v using C.induction_on generalizing S with
  | h v ih =>
    have hf : (scope p C v ∩ S).card ≤ m+Z.card := by
      have hu := le_card_sdiff (pull p Z) (scope p C v ∩ S)
      have hl := pull_card p Z
      omega
    by_cases hm : mass (scope p C v) ≤ n-d
    · exact .stop hm hv hf
    have hg : 1 < (C.vars v).card := by
      have hu := (mass_card (scope p C v)).trans (pull_card p _)
      omega
    cases he : C.gate v with
    | lit i b => simp [NNF.vars_lit he] at hg
    | const b => simp [NNF.vars_const he] at hg
    | or l r =>
      obtain ⟨hl,hr⟩ := C.or_lt v l r he
      unfold value at hv
      rw [NNF.eval_or he,Bool.or_eq_true] at hv
      rcases hv with h|h
      · exact .either (lt_of_not_ge hm) (.inl he) hf
          (ih l hl (hb.choice_step (.inl he) h₀) h)
      exact .either (lt_of_not_ge hm) (.inr he) hf
        (ih r hr (hb.choice_step (.inr he) h₀) h)
    | and l r =>
      obtain ⟨hl,hr⟩ := C.and_lt v l r he
      unfold value at hv
      rw [NNF.eval_and he,Bool.and_eq_true] at hv
      have hu := mass_union (scope p C l) (scope p C r)
      rw [← scope_union (.inl he)] at hu
      by_cases hm' : d ≤ mass (scope p C l)
      · refine .both (.inl he) hm' ?_ (ih l hl (hb.prod_step (.inl he) h₀) hv.1)
        exact fun _ hs => (local_value C r _ _ hs).trans hv.2
      refine .both (.inr he) (by omega) ?_ (ih r hr (hb.prod_step (.inr he) h₀) hv.2)
      exact fun _ hs => (local_value C l _ _ hs).trans hv.1

lemma Budget.route (hb : Budget C Z a) (hc : Correct p C) (hd : 3*d ≤ n)
    (hn : 2 ≤ n) (x : BitString n) :
    Route p C d (a C.root+Z.card) x C.root ∅ :=
  hb.descend hd hn (by simp) (hc.output x)

theorem Budget.lower [Fintype N] (hb : Budget C Z a) (hc : Correct p C)
    (h : Overlap p) (hd : 3*d ≤ n) (hn : 2 ≤ n) (hm : a C.root+Z.card ≤ d) :
    2^d ≤ C.size * (small (Wire n k) (a C.root+Z.card)).card :=
  cheap_bound h (by omega) fun x => hc.cheap h hn hd hm (hb.route hc hd hn x)

/-- DNNFs, including arbitrary reuse and non-deterministic OR choices. -/
theorem dnnf [Fintype N] (hc : Correct p C) (he : C.IsDecomposable)
    (h : Overlap p) (hd : 3*d ≤ n) (hn : 2 ≤ n) :
    2^d ≤ C.size := by
  have hb : Budget C ∅ (fun _ => 0) := by
    constructor
    · intro v l r hg
      simp [disjoint_iff_inter_eq_empty.mp (he v l r hg)]
    exact fun _ _ _ _ => le_rfl
  simpa only [card_empty,Nat.add_zero,small_zero,Nat.mul_one] using
    hb.lower hc h hd hn (by simp)

lemma small_mono (A : Type) [Fintype A] {j : ℕ} (h : j ≤ m) :
    (small A j).card ≤ (small A m).card := by
  apply card_le_card
  exact fun _ hu => (mem_small _).mpr (((mem_small _).mp hu).trans h)

variable {q : Program signature (288*m) k} {D : NNF (Fin (width q)) N}

/-- Any common exceptional set, plus the pathwise sum of AND overlaps
outside it, can use a linear allowance before the exponential bound fails. -/
theorem Good.budget [Fintype N] (hq : Good m q) (hm : 0 < m)
    (hc : Correct q D) {Z : Finset (Fin (width q))} (hb : Budget D Z a)
    (ht : a D.root + Z.card ≤ m) :
    2^(53*m) ≤ D.size := by
  have he := (hb.lower hc hq.2 (d:=96*m) (by omega) (by omega) (by omega)).trans
    (Nat.mul_le_mul_left _ ((small_mono _ ht).trans hq.patches))
  apply le_of_mul_le_mul_right _ (show 0 < 2^(43*m) by positivity)
  rw [← pow_add,show 53*m+43*m = 96*m by omega]
  exact he

end QGCT.Quantum.SatTrace
