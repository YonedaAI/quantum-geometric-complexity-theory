module

public import QGCT.Gap.CubePrice

/-!
# Nine-bit parity costs at least 13/5 per copy

Repeat each of four input coordinates twice, with one additional
repeat of the first coordinate. Each lifted interval contains two
consecutive bit increases. Parity necessarily drops on one of them.
The four-cube price therefore charges all 72 edge units.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.FourCube

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

def copies (j : Fin 9) : Fin 4 := ⟨j.val%4,by omega⟩

def repeatBits : Diagram 9 where
  point x j := x (copies j)
  mono _ _ h j := h (copies j)
  mirror_point _ := rfl

theorem two_occurrences (i : Fin 4) : ∃ j k : Fin 9, j ≠ k ∧ copies j = i ∧ copies k = i := by
  refine ⟨⟨i.val,by omega⟩,⟨i.val+4,by omega⟩,?_,?_,?_⟩
  · exact fun h => by have := congrArg Fin.val h; simp at this
  all_goals apply Fin.ext; simp only [copies]; omega

variable {n : ℕ} {x y : BitString n}

theorem raise_bit (h : x ≤ y) (i : Fin n) (hx : x i = false) (hy : y i = true) :
    x ≤ Function.update x i (!(x i)) ∧ Function.update x i (!(x i)) ≤ y := by
  constructor
  · intro j
    by_cases hj : j = i
    · subst j
      simp [hx]
    simp [Function.update_of_ne hj]
  intro j
  by_cases hj : j = i
  · subst j
    simp [hx,hy]
  simpa [Function.update_of_ne hj] using h j

theorem parity_drop (h : x ≤ y) {i j : Fin n} (hi : i ≠ j) (hx : x i = false)
    (hy : y i = true) (hx' : x j = false) (hy' : y j = true) :
    ∃ a b, x ≤ a ∧ a ≤ b ∧ b ≤ y ∧ parity n a = true ∧ parity n b = false := by
  obtain ⟨h₁,h₂⟩ := raise_bit h i hx hy
  obtain ⟨h₃,h₄⟩ := raise_bit h₂ j (by simp [Function.update_of_ne (Ne.symm hi),hx']) hy'
  cases he : parity n x
  · exact ⟨_,_,h₁,h₃,h₄,by rw [parity_update_not,he]; rfl,
      by rw [parity_update_not,parity_update_not,he]; rfl⟩
  exact ⟨_,_,le_rfl,h₁,h₂,he,by rw [parity_update_not,he]; rfl⟩

theorem full (e : Edge) : ¬ repeatBits.flat {parity 9} e := by
  obtain ⟨i,hi⟩ : ∃ i, e.lo i ≠ e.hi i := by
    by_contra! hh
    exact e.lt.ne (funext hh)
  have hx : e.lo i = false := Bool.eq_false_iff.mpr fun h =>
    hi (h.trans (Bool.le_iff_imp.mp (e.lt.le i) h).symm)
  have hy : e.hi i = true := Bool.eq_true_of_not_eq_false fun h => hi (hx.trans h.symm)
  obtain ⟨j,k,he,hj,hk⟩ := two_occurrences i
  obtain ⟨a,b,ha,hab,hb,h₁,h₂⟩ := parity_drop (repeatBits.mono e.lt.le) he
    (by simp [repeatBits,hj,hx]) (by simp [repeatBits,hj,hy])
    (by simp [repeatBits,hk,hx]) (by simp [repeatBits,hk,hy])
  intro h
  exact Bool.false_ne_true (h₂.symm.trans (h a b ha hab hb _ (Set.mem_singleton _) h₁))

theorem parity_dual {n : ℕ} (hn : n%2 = 1) : SelfDual (parity n) := by
  intro x
  have hu := BitString.weight_le_length x
  have hw : BitString.weight (mirror x) = n-BitString.weight x :=
    by simpa only [Fintype.card_fin] using! BitString.weight_not x
  rw [parity_eq_decide_weight,parity_eq_decide_weight,hw]
  by_cases h : BitString.weight x%2 = 1
  · simp [h,show ¬ (n-BitString.weight x)%2 = 1 by omega]
  simp [h,show (n-BitString.weight x)%2 = 1 by omega]

theorem parity_rate : 13/5 ≤ invariantRate 2 {parity 9} := repeatBits.rate_full full

theorem parity_full : repeatBits.price.value {parity 9} = 234 := repeatBits.price_full full

theorem parity_one : profileCost 2 {parity 9} = 3 := by
  have hd : DualPool {parity 9} := by
    rintro _ ⟨⟩
    exact parity_dual (by decide)
  rw [dual_exact hd,inversions,parity_decrease]
  decide

theorem parity_two : invariantCost 2 {parity 9} 2 = 6 := by
  have hh := invariantCost_lower 2 {parity 9} 2
  norm_num at hh
  have hl : (5:ℝ) < invariantCost 2 {parity 9} 2 := by linarith only [hh,parity_rate]
  have hu : invariantCost 2 {parity 9} 2 ≤ 2 * profileCost 2 {parity 9} :=
    cost_le ((starting_run 2 {parity 9}).smul 2)
  rw [parity_one] at hu
  have hx : 5 < invariantCost 2 {parity 9} 2 := by exact_mod_cast hl
  omega

end QGCT.Gap.Slices.FourCube
