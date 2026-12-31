module

public import QGCT.Cycles.BoundaryGroups

/-!
# The cost of a hidden interaction in a pair of extra coordinates

A discrepancy vanishing after either deletion has one common unsigned
value on each square. The model already occupies at most one vertex
there. At least half of the discrepancy mass is therefore extra cost.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Signed

open Profiles

variable {I : Type*} [Fintype α] [DecidableEq α]

namespace Boundary

variable {T U V : Finset α} {i j : α} {c a : Weights α} {b : ℤ} {d : ℕ}

theorem square_gap (x y z w d : ℤ)
    (hx : x≠0 → y=0 ∧ z=0 ∧ w=0)
    (hy : y≠0 → z=0 ∧ w=0)
    (hz : z≠0 → w=0) :
    2*(|x|+|y|+(|z|+|w|))+(|d|+|d|+(|d|+|d|)) ≤
      2*(|x+d|+|y+d|+(|z+d|+|w+d|)) := by
  have hl (u : ℤ) : |u| ≤ |u+d|+|d| := by
    simpa only [add_sub_cancel_right] using abs_sub (u+d) d
  by_cases h₁ : x=0
  · subst x
    by_cases h₂ : y=0
    · subst y
      by_cases h₃ : z=0
      · subst z
        simp only [abs_zero,zero_add]
        have := hl w
        omega
      rw [hz h₃]
      simp only [abs_zero,zero_add,add_zero]
      have := hl z
      omega
    rw [(hy h₂).1,(hy h₂).2]
    simp only [abs_zero,zero_add,add_zero]
    have := hl y
    omega
  rw [(hx h₁).1,(hx h₁).2.1,(hx h₁).2.2]
  simp only [abs_zero,zero_add,add_zero]
  have := hl x
  omega

def Vanishes (a : Weights α) (T : Finset α) := ∀ X⊆T, valAt a T X=0

omit [Fintype α] in
theorem Vanishes.equal (h : Vanishes a T) (hi : i∉T) (hx : U⊆T) :
    valAt a (insert i T) (insert i U)=valAt a (insert i T) U := by
  have he := valAt_insert (U:=U) a hi
  rw [h U hx,zero_add] at he
  exact he.symm

omit [Fintype α] in
theorem Vanishes.square {R : Finset α} (hi : i∉R) (hj : j∉R) (hne : i≠j)
    (h₁ : Vanishes a (insert i R)) (h₂ : Vanishes a (insert j R)) (hu : U⊆R) :
    let f := valAt a (insert j (insert i R))
    f (insert i U)=f U ∧ f (insert j U)=f U ∧ f (insert i (insert j U))=f U := by
  have hj' : j∉insert i R := by simp [Ne.symm hne,hj]
  have hi' : i∉insert j R := by simp [hne,hi]
  have hx := h₁.equal hj' (hu.trans (subset_insert i R))
  have hy := h₂.equal hi' (hu.trans (subset_insert j R))
  have hz := h₂.equal hi' (insert_subset_insert (a:=j) hu)
  rw [insert_comm i j R] at hy hz
  exact ⟨hy,hx,hz.trans hx⟩

omit [Fintype α] in
theorem skip_insert (hi : i∉T) (U : Finset α) : insert i U ∩ T=U∩T := by
  ext j
  by_cases h : j=i
  · subst j
    simp [hi]
  simp [h]

variable {w : Finset α → Finset α} {p : α → Option α}

theorem Parametrized.square_gap (hw : Parametrized T w p) (ht : T⊆V)
    (hi : i∉T) (hj : j∉T) (he : i≠j) (h₁ : i∉U) (h₂ : j∉U)
    (ha : a=model T w b)
    (hd : let f := valAt (c-a) V
          f (insert i U)=f U ∧ f (insert j U)=f U ∧ f (insert i (insert j U))=f U) :
    2*square (fun X => |valAt a V X|) i j U + square (fun X => |valAt (c-a) V X|) i j U ≤
      2*square (fun X => |valAt c V X|) i j U := by
  have hh (X Y) (hn : X≠Y) (hs : X∩T=Y∩T) (hx : valAt a V X≠0) :
      valAt a V Y=0 := by
    subst a
    by_contra hy
    exact hn (hw.nonsplit ht hx hy hs)
  have hc (X) : valAt c V X=valAt a V X+valAt (c-a) V X := by
    rw [valAt_sub,add_sub_cancel]
  unfold square
  simp only [hc,hd.1,hd.2.1,hd.2.2]
  apply Boundary.square_gap
  · intro hx
    refine ⟨hh _ _ ?_ ?_ hx,hh _ _ ?_ ?_ hx,hh _ _ ?_ ?_ hx⟩
    all_goals try simp only [skip_insert hi,skip_insert hj]
    all_goals
      intro h
      have hx' := congrArg (fun X : Finset α => i∈X) h
      have hy' := congrArg (fun X : Finset α => j∈X) h
      simp [h₁,h₂] at hx' hy'
  · intro hy
    refine ⟨hh _ _ ?_ ?_ hy,hh _ _ ?_ ?_ hy⟩
    all_goals try simp only [skip_insert hi,skip_insert hj]
    all_goals
      intro h
      have := congrArg (fun X : Finset α => j∈X) h
      simp [h₂,Ne.symm he] at this
  intro hz
  apply hh _ _ _ _ hz
  · intro h
    have := congrArg (fun X : Finset α => i∈X) h
    simp [h₁,he] at this
  simp only [skip_insert hi,skip_insert hj]


theorem Parametrized.cost_gap (hw : Parametrized T w p) (ht : T⊆V)
    (hi : i∉V) (hj : j∉V) (he : i≠j) (ha : a=model T w b)
    (h₁ : Vanishes (c-a) (insert i V)) (h₂ : Vanishes (c-a) (insert j V)) :
    2 * cost a (insert j (insert i V)) + cost (c-a) (insert j (insert i V)) ≤
      2 * cost c (insert j (insert i V)) := by
  simp only [cost,sum_square _ hi hj he,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_le_sum
  intro U hu
  have hU := mem_powerset.mp hu
  exact hw.square_gap (ht.trans ((subset_insert i V).trans (subset_insert j _)))
    (notMem_mono ht hi) (notMem_mono ht hj) he (notMem_mono hU hi) (notMem_mono hU hj)
    ha (Vanishes.square hi hj he h₁ h₂ hU)

theorem First.no_interaction (h : First c T) (hs : Thin c T) (ht : T⊆V)
    (hi : i∉V) (hj : j∉V) (he : i≠j)
    (h₁ : Vanishes (c-replica c T) (insert i V))
    (h₂ : Vanishes (c-replica c T) (insert j V)) :
    Vanishes (c-replica c T) (insert j (insert i V)) := by
  obtain ⟨p,hw⟩ := h.parametrized hs
  have hg := hw.cost_gap ht hi hj he (b:=c T) (a:=replica c T) rfl h₁ h₂
  have ha : MinOrder (replica c T) T.card := hw.order _
  have hn : replica c T T≠0 := by
    rw [← valAt_top (replica c T) T,← h.replicates hs Subset.rfl,valAt_top]
    exact h.1
  have hm : First (replica c T) T := ⟨hn,ha⟩
  have hd : MinOrder (c-replica c T) T.card := by
    intro X hX
    rw [Pi.sub_apply,h.2 X hX,ha X hX,sub_zero]
  intro X _
  by_contra hh
  have hl := cost_positive hd hh
  have hb := hm.cost_le (ht.trans ((subset_insert i V).trans (subset_insert j _)))
  have hu := cost_mono c (subset_univ (insert j (insert i V)))
  unfold Thin at hs
  omega

end Boundary

end Signed

end Switching

end QGCT.Cycles
