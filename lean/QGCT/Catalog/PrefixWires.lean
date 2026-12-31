module

public import QGCT.Catalog.Arrange
public import QGCT.Voting.Sources

/-!
# Shared circuits for the packed prefixes and the last output

All word coordinates in all packing stages together cost at most
4m² gates. A scan of the last word obtains the value of any given
function on that word, using at most 5m+1 further gates.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

variable {j l : ℕ} {S : Pool m} {b f g : BooleanFunction m}

theorem branch (hb : b ∈ S) (hf : Synthesis interpretation S {f} j)
    (hg : Synthesis interpretation S {g} l) :
    Synthesis interpretation S {fun x => if b x then f x else g x} (j+l+4) := by
  have hx : Synthesis interpretation S {b} 0 := .of_mem hb
  have he : (fun x => if b x then f x else g x) =
      (fun x => (b x && f x) || (!b x && g x)) := by
    funext x
    cases b x <;> simp
  rw [he]
  exact ((hx.and hf).or (hx.not.and hg)).mono Set.Subset.rfl Set.Subset.rfl (by omega)

def coord (j : ℕ) (i : Fin m) : BooleanFunction m := fun x => pack j x i

def stages (m : ℕ) : ℕ → Pool m
  | 0 => inputs m
  | j+1 => Set.range (coord (m := m) (j+1)) ∪ stages m j

theorem stages_mono (m : ℕ) : Monotone (stages m) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [stages]
  exact Set.subset_union_right

theorem input_stage (j : ℕ) (i : Fin m) : (fun x => x i) ∈ stages m j :=
  stages_mono m (Nat.zero_le j) (show (fun x => x i) ∈ stages m 0 from ⟨i,rfl⟩)

theorem coord_stage (j : ℕ) (i : Fin m) : coord j i ∈ stages m j := by
  cases j with
  | zero =>
    have h : coord 0 i = fun x => x i := funext fun x => congrFun (pack_zero x) i
    rw [h]
    exact input_stage _ _
  | succ j => exact Or.inl ⟨i,rfl⟩

theorem coord_synthesis (j i : Fin m) :
    Synthesis interpretation (stages m j.val) {coord (j.val+1) i} 4 := by
  have he : coord (j.val+1) i =
      fun x => if x j then coord j.val (j.cycleRange.symm i) x else coord j.val i x := by
    funext x
    unfold coord
    rw [pack_step x j]
    split <;> rfl
  rw [he]
  exact branch (input_stage j.val j) (.of_mem (coord_stage _ _)) (.of_mem (coord_stage _ _))

theorem stages_cost (hj : j ≤ m) : poolCost (stages m j) ≤ j * (4*m) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul]
    exact (optimalPrice m).free.le
  | succ j ih =>
    have h := Voting.synthesis_cost (Synthesis.iUnion
      (fun i => {coord (j+1) i}) (fun _ => 4)
      (fun i => coord_synthesis (m := m) ⟨j,by omega⟩ i))
    simp only [Set.iUnion_singleton_eq_range,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,smul_eq_mul] at h
    rw [stages,Nat.succ_mul]
    exact h.trans (Nat.add_le_add (ih (by omega)) (Nat.mul_comm _ _).le)

/-- The value on the last word truncated to at most j ones. -/
def scan (f : BooleanFunction m) (j : ℕ) : BooleanFunction m :=
  fun x => f (mark m (min j (weight m x)))

theorem scan_step (f : BooleanFunction m) (j : Fin m) :
    scan f (j.val+1) = fun x =>
      if coord m j x then f (mark m (j.val+1)) else scan f j.val x := by
  funext x
  simp only [coord,pack_all,mark,scan,decide_eq_true_eq]
  split
  · rw [min_eq_left (by omega)]
  rw [min_eq_right (by omega),min_eq_right (by omega)]

theorem scan_synthesis (f : BooleanFunction m) (hj : j ≤ m) :
    Synthesis interpretation (stages m m) {scan f j} (5*j+1) := by
  induction j with
  | zero =>
    have he : scan f 0 = fun _ => f (mark m 0) := by funext; simp [scan]
    rw [he]
    exact .const _
  | succ j ih =>
    rw [scan_step f ⟨j,by omega⟩]
    exact (branch (coord_stage _ _) (.const _) (ih (by omega))).mono
      Set.Subset.rfl Set.Subset.rfl (by omega)

theorem seed_cost (f : BooleanFunction m) :
    poolCost (insert (f ∘ pack m) (stages m m)) ≤ m * (4*m) + (5*m+1) := by
  have h := Voting.synthesis_cost (scan_synthesis f (Nat.le_refl m))
  have he : scan f m = f ∘ pack m := by
    funext x
    simp only [scan,Function.comp_apply,pack_all,min_eq_right (weight_le _ _)]
  rw [he,Set.singleton_union] at h
  exact h.trans (Nat.add_le_add_right (stages_cost le_rfl) _)

end Auxiliary

end QGCT.Catalog
