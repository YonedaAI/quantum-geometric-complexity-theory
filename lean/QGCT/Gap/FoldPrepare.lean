module

public import QGCT.Gap.FoldRank

/-!
# Half-ranks and one literal of slack

Pair adjacent strata of an odd symmetric rank. The low bit is
self-dual and monotone within each pair. One NOT restores every
omitted comparison. Add one complementary input literal in each
copy of the preparation to eliminate even this last NOT after
taking all unions.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Folds

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n k D : ℕ} {r : BitString n → ℕ} {S T : Pool n}

def half (r : BitString n → ℕ) (x : BitString n) := r x / 2

def lowBit (r : BitString n → ℕ) (x : BitString n) := decide (r x % 2 = 1)

def prepared (r : BitString n → ℕ) (i : Fin n) : Pool n :=
  insert (negative i) (full r)

theorem Symmetric.half_sym (hr : Symmetric r (2*D+1)) : Symmetric (half r) D := by
  refine ⟨fun _ _ h => Nat.div_le_div_right (hr.mono h),?_⟩
  intro x
  have := hr.sum x
  unfold half
  omega

theorem Symmetric.lowBit_mem (hr : Symmetric r (2*D+1)) :
    lowBit r ∈ full (half r) := by
  constructor
  · intro x
    apply Bool.eq_iff_iff.mpr
    have := hr.sum x
    simp only [lowBit,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    omega
  intro x y h he
  have := hr.mono h
  unfold half at he
  simp only [lowBit,decide_eq_true_eq]
  omega

theorem Symmetric.finish (hr : Symmetric r (2*D+1)) (i : Fin n) (hs : DualPool S)
    (hf : RankFits r S) : Run (invariantRules n 2) {full (half r)} {S} 1 := by
  let U := full (half r)
  let g := fun x => !(lowBit r x)
  have hu : DualPool (insert g U) := by
    rintro _ (rfl | hh)
    · exact hr.lowBit_mem.1.neg
    exact full_dual _ _ hh
  have hg := visible_run 2 (gate_run U .not (fun _ => lowBit r) (fun _ => hr.lowBit_mem))
  apply hg.trans (d := 0)
  apply hull_run
  intro f h
  apply (dual_hull hu).mpr
  refine ⟨hs _ h,?_⟩
  intro x y hxy
  obtain ⟨hle,he⟩ := hr.half_sym.order i (hxy.restrict (Set.subset_insert _ _))
  have hh := hxy g (Set.mem_insert _ _)
  have ht := hr.mono hle
  unfold half at he
  simp only [g,lowBit,Bool.not_eq_true',decide_eq_false_iff_not] at hh
  exact hf x y hle (by omega) _ h

theorem prepared_dual (r : BitString n → ℕ) (i : Fin n) : DualPool (prepared r i) := by
  rintro _ (rfl | h)
  · intro x
    rfl
  exact full_dual _ _ h

theorem Symmetric.prepare (hr : Symmetric r D) (i : Fin n) (hk : D+1 < 2^k) :
    profileCost 2 (prepared r i) ≤ k := by
  rw [dual_exact (prepared_dual r i),inversions,Nat.clog_le_iff_le_pow (by decide)]
  let b := fun x : BitString n => r x + (x i).toNat
  suffices hh : decrease (panel (prepared r i)) ≤ D+1 by omega
  apply decrease_le_of_descentRank (rank := b)
  · constructor
    · intro x y h
      apply Nat.add_le_add (hr.mono h)
      have hh := Bool.le_iff_imp.mp ((show x ≤ y from h) i)
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hh ⊢
    intro x y h he
    change x ≤ y at h
    have hh := Bool.le_iff_imp.mp (h i)
    have ht := hr.mono h
    have hu : r x = r y ∧ x i = y i := by
      unfold b at he
      cases hx : x i <;> cases hy : y i <;> simp [hx,hy] at hh he ⊢ <;> omega
    apply panel_le.mpr
    rintro _ (rfl | hz)
    · simp only [negative,hu.2,imp_self]
    exact full_fits _ _ _ h hu.1 _ hz
  intro x
  exact Nat.add_le_add ((Nat.le_add_right _ _).trans (hr.sum x).le) (Bool.toNat_le _)

theorem ready (hs : DualPool S) (ht : DualPool T) (hu : inputs n ⊆ T)
    (hn : ∀ i, negative i ∈ T) : Run (invariantRules n 2) {T} {S} 0 := by
  apply hull_run
  intro f hf
  apply (dual_hull ht).mpr
  refine ⟨hs _ hf,?_⟩
  intro x y h
  have he : x = y := funext fun i => negative_equal h (h.le hu) (hn i)
  rw [he]
  exact id

end QGCT.Gap.Slices.Folds
