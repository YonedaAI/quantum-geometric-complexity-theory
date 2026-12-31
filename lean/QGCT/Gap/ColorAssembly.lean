module

public import QGCT.Gap.ColorPools

/-!
# Converting the common pool and the union of every key

With no keys, negate the pivot and take a free median. With all
keys, the active predicate cannot increase on a comparable pair
inside the bottom band, so the entire output is already free.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V I : Type} {G : V → V → Prop} [Fintype V] [Fintype I]

namespace Model

variable (M : Model G I) {u v : V} {x y : BitString (arity V I)}

theorem finish : Run (invariantRules (arity V I) 2) {M.state ∅} {{M.target}} 1 := by
  have hv : M.pivot ∈ M.state ∅ := by simp [state,base]
  have hg := visible_run 2 (gate_run (M.state ∅) .not (fun _ => M.pivot) (fun _ => hv))
  refine hg.trans (hull_run ?_)
  apply Set.singleton_subset_iff.mpr
  have h₁ : M.side ∈ M.state ∅ := by simp [state,base]
  have h₂ : M.dataWire ∈ M.state ∅ := by simp [state,base]
  exact median_invisible (Set.mem_insert_of_mem _ h₁) (Set.mem_insert_of_mem _ h₂)
    (Set.mem_insert _ _)

theorem state_le (h : precedes (M.state Set.univ) x y) : x ≤ y :=
  h.le (Set.subset_union_left.trans Set.subset_union_left)

theorem low_agree (h : x ≤ y) (hx : M.small x) (hy : M.small y)
    (he : M.event Set.univ y = true → M.event Set.univ x = true) :
    M.target x = true → M.target y = true := by
  rw [M.target_low hx,M.target_low hy]
  simp only [Bool.or_eq_true,Bool.not_eq_true']
  exact Or.imp (Bool.le_iff_imp.mp (rest_mono h))
    (fun hh => Bool.eq_false_iff.mpr fun ht => Bool.false_ne_true (hh.symm.trans (he ht)))

theorem low_full (h : precedes (M.state Set.univ) x y) (hx : M.small x) (hy : M.small y) :
    M.target x = true → M.target y = true := by
  apply M.low_agree (M.state_le h) hx hy
  simp only [event,decide_eq_true_eq,Set.mem_univ,true_and]
  rintro ⟨v,hv⟩
  have hh := h (M.key v) (Or.inr ⟨v,Set.mem_univ _,rfl⟩)
  simp [key,extend,hx,hy,event,hv] at hh
  exact ⟨v,hh⟩

theorem ready : Run (invariantRules (arity V I) 2) {M.state Set.univ} {{M.target}} 0 := by
  apply hull_run
  apply Set.singleton_subset_iff.mpr
  apply (dual_hull (M.state_dual _)).mpr
  refine ⟨M.target_dual,?_⟩
  intro x y h
  have hs := h M.side (by simp [state,base])
  apply M.across M.target_dual (fun _ => M.target_mid) (M.state_le h) hs (M.low_full h)
  apply M.low_full
  intro f hf
  rw [M.state_dual _ f hf y,M.state_dual _ f hf x,Bool.not_eq_true',Bool.not_eq_true']
  exact fun hy => Bool.eq_false_iff.mpr fun hx =>
    Bool.false_ne_true (hy.symm.trans (h _ hf hx))

def assembly : Assembly G {M.target} where
  state := M.state
  mono _ _ h := Set.union_subset_union Set.Subset.rfl (Set.image_mono h)
  union A B := by ext; simp only [state,Set.image_union,Set.mem_union]; tauto
  start _ := M.cost_two
  last := M.finish
  ready := M.ready

end Model

end QGCT.Gap.Slices.Colors
