module

public import QGCT.Gap.SelfDual

/-!
# Exact two-row complexity on self-dual pools

Read a complement-symmetric rank one high bit at a time. Each next
bit is self-dual and monotone on comparisons not yet eliminated, so
the only paid gate is its negation.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b k : ℕ} {S T : Pool n} {p : Pool n → ℕ}

theorem dual_reduce (hp : GateBudget p b) (hi : ProfileInvariant 2 p)
    (hs : DualPool S) (r : BitString n → ℕ)
    (hm : ∀ x y, precedes S x y → r x ≤ r y)
    (he : ∀ x, r x + r (mirror x) + 1 = 2^k) :
    ∃ T, S ⊆ T ∧ DualPool T ∧ p T ≤ p S+k*b ∧
      ∀ x y, precedes T x y → r x = r y := by
  induction k generalizing S r with
  | zero =>
    refine ⟨S,Set.Subset.rfl,hs,by simp,fun x y _ => ?_⟩
    have hx := he x
    have hy := he y
    rw [pow_zero] at hx hy
    omega
  | succ k ih =>
    simp only [pow_succ 2 k] at he
    let g : BooleanFunction n := fun x => decide (2^k ≤ r x)
    have hg : g ∈ hull 2 S := by
      apply (dual_hull hs).mpr
      constructor
      · intro x
        have hh := he x
        apply Bool.eq_iff_iff.mpr
        simp only [g,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
        omega
      intro x y h
      simp only [g,decide_eq_true_eq]
      exact fun hx => hx.trans (hm x y h)
    let U := insert (fun x => !(g x)) (hull 2 S)
    have hd : DualPool U := by
      intro f hf
      rcases Set.mem_insert_iff.mp hf with rfl | ht
      · exact (hs.hull _ hg).neg
      exact hs.hull _ ht
    have hu : S ⊆ U := (hull_extensive _ _).trans (Set.subset_insert _ _)
    have hc : p U ≤ p S+b := by
      rw [← hi.hull_eq S]
      exact hp.step _ .not (fun _ => g) (fun _ => hg)
    have ht (x y) (h : precedes U x y) : 2^k ≤ r x ↔ 2^k ≤ r y := by
      have hn := h (fun x => !(g x)) (Set.mem_insert _ _)
      simp only [g,Bool.not_eq_true',decide_eq_false_iff_not] at hn
      exact ⟨fun hx => hx.trans (hm x y (h.restrict hu)),not_imp_not.mp hn⟩
    let v := fun x => if 2^k ≤ r x then r x-2^k else r x
    have hv (x) : v x + v (mirror x) + 1 = 2^k := by
      have hh := he x
      unfold v
      split_ifs <;> omega
    have hv' (x y) (h : precedes U x y) : v x ≤ v y := by
      have hh := hm x y (h.restrict hu)
      unfold v
      have := ht x y h
      split_ifs <;> omega
    obtain ⟨V,hs',hd',hc',hh⟩ := ih hd v hv' hv
    refine ⟨V,hu.trans hs',hd',by rw [Nat.succ_mul]; omega,?_⟩
    intro x y h
    have hl := hh _ _ h
    unfold v at hl
    have := ht x y (h.restrict hs')
    split_ifs at hl <;> omega

theorem dual_upper (hp : GateBudget p b) (hi : ProfileInvariant 2 p)
    (hs : DualPool S) (i : Fin n) : p S ≤ inversions S*b := by
  obtain ⟨hm,hr,ht⟩ := inversion_rank S
  let H := 2^inversions S-1
  let r := decreaseTo (panel S)
  have he (x) : r x ≤ H := Nat.le_sub_one_of_lt (hr x)
  let u := symRank H r i
  have hu : Monotone u := symRank_mono H hm i
  have hh (x) : u x + u (mirror x) + 1 = 2^inversions S := by
    rw [show u x + u (mirror x) = H from symRank_sum he i x]
    exact Nat.sub_add_cancel (Nat.two_pow_pos _)
  have hw : RankFits r S := fun x y hxy hv f hf => ht f hf x y hxy hv
  have hv := symRank_fits hs hm he hw i
  obtain ⟨T,ht',hd,hc,he'⟩ := dual_reduce hp hi (dual_inputs n) u
    (fun _ _ h => hu (h.le Set.Subset.rfl)) hh
  have hm' : S ⊆ hull 2 T := by
    intro f hf
    exact (dual_hull hd).mpr ⟨hs _ hf,fun x y h => hv _ _ (h.le ht') (he' x y h) _ hf⟩
  rw [hp.free,zero_add] at hc
  exact (hp.mono hm').trans ((hi.hull_eq T).le.trans hc)

theorem dual_exact (hs : DualPool S) : profileCost 2 S = inversions S := by
  apply le_antisymm _ (two_row_comparison S).1
  by_cases hn : 0 < n
  · exact (dual_upper (price_budget (profilePrice n 2)) (profileCost_invariant n 2) hs
      ⟨0,hn⟩).trans (Nat.mul_one _).le
  have he : S ⊆ inputs n := by
    intro f hf
    have hh := hs f hf (fun _ => false)
    have hu : mirror (n := n) (fun _ => false) = fun _ => false :=
      funext fun j => False.elim (hn (lt_of_le_of_lt (Nat.zero_le _) j.isLt))
    rw [hu] at hh
    cases ht : f (fun _ => false) <;> rw [ht] at hh <;> contradiction
  exact (profileCost_mono 2 he).trans ((profilePrice n 2).free.le.trans (Nat.zero_le _))

end QGCT.Gap.Slices
