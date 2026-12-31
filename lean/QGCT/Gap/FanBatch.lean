module

public import QGCT.Gap.FanUnion

/-!
# One gate saved at batch size m

Prepare m pools at cost two each. On each exchange keep the union
and spend one NOT on the intersection to finish one output. The
final union finishes the last output with no additional charge.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fan

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {m : ℕ} (hm : 3 ≤ m)

theorem accumulate (r : ℕ) (hr : r < m) :
    ∃ (S : Pool (m+(m+m))) (c : ℕ), DualPool S ∧ base hm ⊆ S ∧
      (∀ i : Fin m, i.val ≤ r → negative (Fin.castAdd (m+m) i) ∈ S) ∧ c+1 ≤ 3*(r+1) ∧
      Run (invariantRules (m+(m+m)) 2) ((r+1) • {∅}) (r • {{target hm}} + {S}) c := by
  induction r with
  | zero =>
    let i : Fin m := ⟨0,hr⟩
    refine ⟨prepared hm i,profileCost 2 (prepared hm i),prepared_dual hm i,Set.subset_insert _ _,?_,?_,?_⟩
    · intro j hj
      rw [show j = i by apply Fin.ext; exact Nat.eq_zero_of_le_zero hj]
      exact Set.mem_insert _ _
    · exact Nat.add_le_add_right (prep_cost hm i) _
    simpa only [zero_smul,one_smul,zero_add] using starting_run 2 (prepared hm i)
  | succ r ih =>
    obtain ⟨S,c,hd,hb,hn,hc,hs⟩ := ih (by omega)
    let i : Fin m := ⟨r+1,hr⟩
    let T := prepared hm i
    have hT : base hm ⊆ T := Set.subset_insert _ _
    have he : DualPool T := prepared_dual hm i
    have hsub : base hm ⊆ S ∩ T := fun _ h => ⟨hb h,hT h⟩
    have hh := (visible_run 2 (discard_run hsub)).trans (finish hm)
    have hx := (visible_run 2 (exchange_run S T)).trans (hh.left {S ∪ T})
    have ht := hs.add (starting_run 2 T)
    rw [add_assoc] at ht
    refine ⟨S ∪ T,c + profileCost 2 T + (0+(0+1)),fun _ h => h.elim (hd _) (he _),
      hb.trans Set.subset_union_left,?_,?_,?_⟩
    · intro j hj
      rcases Nat.lt_or_eq_of_le hj with hl | hl
      · exact Or.inl (hn j (by omega))
      rw [show j = i by exact Fin.ext hl]
      exact Or.inr (Set.mem_insert _ _)
    · have hu : profileCost 2 T ≤ 2 := prep_cost hm i
      omega
    have hu := ht.trans (hx.left _)
    rw [succ_nsmul ({∅} : Multiset (Pool (m+(m+m)))),
      succ_nsmul ({{target hm}} : Multiset (Pool (m+(m+m)))),add_assoc,add_comm {{target hm}}]
    exact hu

theorem first_upper : invariantCost 2 {target hm} m + 1 ≤ 3*m := by
  obtain ⟨S,c,hd,hb,hn,hc,hs⟩ := accumulate hm (m-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hc hs
  have he := ready hm hd hb (fun i => hn i (by omega))
  have hh := hs.trans (he.left _)
  have hu : invariantCost 2 {target hm} m ≤ c+0 := by
    apply cost_le
    rw [show m • ({{target hm}} : Multiset (Pool (m+(m+m)))) =
      (m-1) • {{target hm}} + {{target hm}} by
        rw [← succ_nsmul,Nat.sub_add_cancel (by omega : 1 ≤ m)]]
    exact hh
  omega

theorem every_lower (N : ℕ) :
    N*(3*m-1) ≤ invariantCost 2 {target hm} N*m := by
  let p := (lines m).price (show 0 < m by omega)
  have hh : (p.value {target hm}:ℝ)/m ≤ invariantRate 2 {target hm} :=
    ((lines m).price_invariant (by omega)).rate_le (by omega) _
  have hu := le_trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N))
    (invariantCost_lower 2 {target hm} N)
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hu
  have he : p.value {target hm} = 3*m-1 := by
    have h₀ : p.value {target hm} + 1 = 3*m := price_exact hm
    omega
  rw [he] at hu
  exact_mod_cast hu

theorem first_exact : invariantCost 2 {target hm} m = 3*m-1 := by
  have hh := first_upper hm
  have hl := every_lower hm m
  rw [Nat.mul_comm m] at hl
  exact le_antisymm (by omega) (Nat.le_of_mul_le_mul_right hl (by omega))

theorem one_exact : profileCost 2 {target hm} = 3 := by
  have hh := every_lower hm 1
  rw [invariant_one,one_mul] at hh
  apply le_antisymm (base_bound hm)
  by_contra! h
  have ht := Nat.mul_le_mul_right m (show profileCost 2 {target hm} ≤ 2 by omega)
  omega

end QGCT.Gap.Slices.Fan
