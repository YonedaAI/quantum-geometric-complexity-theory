module

public import QGCT.Gap.CubeEncoding

/-!
# The four-cube price already separates complemented seven-bit parity

One coordinate in the diagram occurs only once. The other three
occur twice, so complemented parity on the diagram equals the
negation of the distinguished coordinate. Any changed repeated
coordinate supplies two consecutive bit increases.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Seven

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open FourCube

def index : Fin 7 → Fin 4 := ![0,1,2,3,1,2,3]

def diagram : Diagram 7 where
  point x j := x (index j)
  mono _ _ h j := h (index j)
  mirror_point _ := rfl

theorem diagram_value (x : Vertex) : negParity 7 (diagram.point x) = !(x 0) := by
  rw [negParity,parity_eq_decide_weight,BitString.weight_eq_sum_toNat]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (!decide (((x 0).toNat+((x 1).toNat+((x 2).toNat+((x 3).toNat+
    ((x 1).toNat+((x 2).toNat+(x 3).toNat))))))%2 = 1)) = !(x 0)
  cases hx : x 0 <;> simp <;> omega

theorem neg_drop {n : ℕ} {x y : BitString n} (h : x ≤ y) {i j : Fin n} (hi : i ≠ j)
    (hx : x i = false) (hy : y i = true) (hx' : x j = false) (hy' : y j = true) :
    ∃ a b, x ≤ a ∧ a ≤ b ∧ b ≤ y ∧ negParity n a = true ∧ negParity n b = false := by
  obtain ⟨h₁,h₂⟩ := raise_bit h i hx hy
  obtain ⟨h₃,h₄⟩ := raise_bit h₂ j (by simp [Function.update_of_ne (Ne.symm hi),hx']) hy'
  cases he : parity n x
  · exact ⟨_,_,le_rfl,h₁,h₂,by simp [negParity,he],by simp [negParity,parity_update_not,he]⟩
  exact ⟨_,_,h₁,h₃,h₄,by simp [negParity,parity_update_not,he],
    by simp [negParity,parity_update_not,he]⟩

theorem high_full (e : Edge) : ¬ diagram.flat {negParity 7} e := by
  obtain ⟨i,hi⟩ : ∃ i, e.lo i ≠ e.hi i := by
    by_contra! hh
    exact e.lt.ne (funext hh)
  have hx : e.lo i = false := Bool.eq_false_iff.mpr fun h =>
    hi (h.trans (Bool.le_iff_imp.mp (e.lt.le i) h).symm)
  have hy : e.hi i = true := Bool.eq_true_of_not_eq_false fun h => hi (hx.trans h.symm)
  intro h
  by_cases he : i = 0
  · subst i
    have hh := h _ _ le_rfl (diagram.mono e.lt.le) le_rfl (negParity 7) (Set.mem_singleton _)
    simp [diagram_value,hx,hy] at hh
  obtain ⟨j,k,hjk,hj,hk⟩ : ∃ j k : Fin 7, j ≠ k ∧ index j = i ∧ index k = i := by
    fin_cases i <;> first | contradiction | decide
  obtain ⟨a,b,ha,hab,hb,h₁,h₂⟩ := neg_drop (diagram.mono e.lt.le) hjk
    (by simp [diagram,hj,hx]) (by simp [diagram,hj,hy])
    (by simp [diagram,hk,hx]) (by simp [diagram,hk,hy])
  exact Bool.false_ne_true (h₂.symm.trans (h a b ha hab hb _ (Set.mem_singleton _) h₁))

theorem high_price : diagram.price.value {negParity 7} = 234 := diagram.price_full high_full

theorem high_rate : 13/5 ≤ invariantRate 2 {negParity 7} := diagram.rate_full high_full

theorem high_dual : SelfDual (negParity 7) := (parity_dual (by decide : 7%2=1)).neg

theorem high_one : profileCost 2 {negParity 7} = 3 := by
  rw [two_row_single,ite_eq_left high_dual,inversions,neg_decrease]
  decide

theorem high_two : invariantCost 2 {negParity 7} 2 = 6 := by
  have hh := invariantCost_lower 2 {negParity 7} 2
  norm_num at hh
  have hl : (5:ℝ) < invariantCost 2 {negParity 7} 2 := by linarith only [hh,high_rate]
  have hu : invariantCost 2 {negParity 7} 2 ≤ 2 * profileCost 2 {negParity 7} :=
    cost_le ((starting_run 2 {negParity 7}).smul 2)
  rw [high_one] at hu
  have hx : 5 < invariantCost 2 {negParity 7} 2 := by exact_mod_cast hl
  omega

end QGCT.Gap.Slices.Seven
