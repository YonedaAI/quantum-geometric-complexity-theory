module

public import QGCT.Gap.FanLines

/-!
# Shared wires for a batch with exactly one gate saved

Each pool prepares the input projections, three common self-dual
wires and one distinguished negative literal. Their descent rank
is the band number plus the distinguished input bit, at most three.
One further NOT on a common wire finishes the target.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fan

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {m : ℕ} (hm : 3 ≤ m) {x y : Input m}

def base : Pool (m+(m+m)) := inputs _ ∪ {side hm,dataWire hm,pivot hm}

def prepared (i : Fin m) : Pool (m+(m+m)) :=
  insert (negative (Fin.castAdd (m+m) i)) (base hm)

def rank (i : Fin m) (x : Input m) := band x + (front x i).toNat

theorem rank_mono (i : Fin m) : Monotone (rank i) := by
  intro x y h
  apply Nat.add_le_add (band_mono m h)
  have hh := Bool.le_iff_imp.mp (show front x i ≤ front y i from h _)
  cases hx : front x i <;> cases hy : front y i <;> simp [hx,hy] at hh ⊢

theorem rank_le (i : Fin m) (x : Input m) : rank i x ≤ 3 := by
  have := Bool.toNat_le (front x i)
  unfold rank band
  split_ifs <;> omega

theorem rank_equal (i : Fin m) (h : x ≤ y) (he : rank i x = rank i y) :
    band x = band y ∧ front x i = front y i := by
  have hh := Bool.le_iff_imp.mp (show front x i ≤ front y i from h _)
  have hl := band_mono m h
  unfold rank at he
  cases hx : front x i <;> cases hy : front y i <;> simp [hx,hy] at hh he ⊢ <;> omega

theorem base_dual : DualPool (base hm) := by
  intro f hf
  rcases hf with hh | hh
  · exact dual_inputs _ _ hh
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
  rcases hh with rfl | rfl | rfl <;> exact extend_dual hm _

theorem prepared_dual (i : Fin m) : DualPool (prepared hm i) := by
  rintro _ (rfl | hh)
  · intro x
    rfl
  exact base_dual _ _ hh

theorem base_band (h : x ≤ y) (he : band x = band y) : precedes (base hm) x y := by
  intro f hf
  rcases hf with ⟨i,rfl⟩ | hh
  · exact Bool.le_iff_imp.mp (h i)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hh
  rcases hh with rfl | rfl | rfl
  · exact Bool.le_iff_imp.mp (extend_band hm (fun _ _ _ => le_rfl) h he)
  · exact Bool.le_iff_imp.mp (extend_band hm (rest_mono m) h he)
  exact Bool.le_iff_imp.mp (extend_band hm (active_mono m) h he)

theorem prep_cost (i : Fin m) : profileCost 2 (prepared hm i) ≤ 2 := by
  rw [dual_exact (prepared_dual hm i),inversions,Nat.clog_le_iff_le_pow (by decide)]
  suffices hh : decrease (panel (prepared hm i)) ≤ 3 by omega
  apply decrease_le_of_descentRank (rank := rank i) _ (rank_le i)
  refine ⟨rank_mono i,?_⟩
  intro x y h he
  obtain ⟨hb,hi⟩ := rank_equal i (show x ≤ y from h) he
  apply panel_le.mpr
  rintro _ (rfl | hg)
  · change (!(front x i)) = true → (!(front y i)) = true
    rw [hi]
    exact id
  exact base_band hm h hb _ hg

theorem finish : Run (invariantRules (m+(m+m)) 2) {base hm} {{target hm}} 1 := by
  have hv : pivot hm ∈ base hm := by simp [base]
  have hg := visible_run 2 (gate_run (base hm) .not (fun _ => pivot hm) (fun _ => hv))
  refine hg.trans (hull_run ?_)
  apply Set.singleton_subset_iff.mpr
  have h₁ : side hm ∈ base hm := by simp [base]
  have h₂ : dataWire hm ∈ base hm := by simp [base]
  exact median_invisible (Set.mem_insert_of_mem _ h₁) (Set.mem_insert_of_mem _ h₂)
    (Set.mem_insert _ _)

theorem base_bound : profileCost 2 {target hm} ≤ 3 := by
  let i : Fin m := ⟨0,by omega⟩
  have hr := (starting_run 2 (prepared hm i)).trans
    (visible_run 2 (discard_run (Set.subset_insert _ (base hm))))
  rw [← invariant_one]
  apply le_trans _ (show profileCost 2 (prepared hm i) + 0 + 1 ≤ 3 by
    have := prep_cost hm i
    omega)
  apply cost_le
  rw [one_nsmul,one_nsmul]
  exact hr.trans (finish hm)

end QGCT.Gap.Slices.Fan
