module

public import QGCT.Transfer.Phase

/-!
# Binary shift with two choices at every step

The path to y pushes the bits of y in reverse order, forgetting
one original bit at each step. At step j every edge is used at most
2^(m-j-1) times, independently of the starting vertex.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical

namespace QGCT.Shift

abbrev Cell (m : ℕ) := Fin m → Bool
abbrev Edge (m : ℕ) := Cell m × Bool

variable {m j : ℕ}

theorem size (m : ℕ) : Fintype.card (Cell m) = 2^m := by
  simp [Cell]

def push (x : Cell m) (b : Bool) : Cell m := fun i =>
  if i.val = 0 then b else x ⟨i.val-1,by omega⟩

def erase (x : Cell m) (b : Bool) : Bool :=
  if h : 0 < m then x ⟨m-1,by omega⟩ else b

def reverseStep (z : Edge m) : Edge m :=
  (fun i => if h : i.val+1 < m then z.1 ⟨i.val+1,h⟩ else z.2,
    if h : 0 < m then z.1 ⟨0,h⟩ else z.2)

def step (z : Edge m) : Edge m := (push z.1 z.2,erase z.1 z.2)

theorem backwards (z : Edge m) : reverseStep (step z) = z := by
  obtain ⟨x,b⟩ := z
  apply Prod.ext
  · funext i
    simp only [step,reverseStep,push,erase,Nat.add_eq_zero_iff,one_ne_zero,and_false,
      ↓reduceIte,Nat.add_sub_cancel,Fin.eta]
    split
    · rfl
    next h =>
      rw [dite_eq_left (by omega)]
      congr 1
      ext
      simp
      omega
  simp only [reverseStep,step,erase,push]
  split <;> simp_all

def edgeEquiv (m : ℕ) : Edge m ≃ Edge m :=
  Equiv.ofBijective step (Finite.injective_iff_bijective.mp
    (show Function.LeftInverse reverseStep (@step m) from backwards).injective)

theorem edge_inverse (e : Edge m) : (edgeEquiv m).symm e = reverseStep e := by
  obtain ⟨z,rfl⟩ := (edgeEquiv m).surjective e
  rw [Equiv.symm_apply_apply]
  exact (backwards z).symm

def track (a y : Cell m) (j : ℕ) : Cell m := fun i =>
  if h : i.val < j ∧ j ≤ m then y ⟨m-j+i.val,by omega⟩ else a ⟨i.val-j,by omega⟩

@[simp] theorem start (a y : Cell m) : track a y 0 = a := by
  funext i
  simp [track]

@[simp] theorem finish (a y : Cell m) : track a y m = y := by
  funext i
  simp [track]

def arc (a y : Cell m) (hj : j < m) : Edge m :=
  (track a y j,y ⟨m-(j+1),by omega⟩)

theorem next (a y : Cell m) (hj : j < m) :
    (step (arc a y hj)).1 = track a y (j+1) := by
  funext i
  simp only [step,arc,push,track]
  split
  next h =>
    rw [dite_eq_left (by omega)]
    congr 1
    ext
    simp [h]
  next h =>
    by_cases hi : i.val < j+1
    · rw [dite_eq_left (by omega),dite_eq_left (by omega)]
      congr 1
      ext
      simp
      omega
    rw [dite_eq_right (by omega),dite_eq_right (by omega)]
    congr 1
    ext
    simp
    omega

def packed (a : Cell m) (hj : j < m) (y : Cell m) : Cell (m-(j+1)) × Edge m :=
  (fun i => y ⟨i.val,by omega⟩,arc a y hj)

theorem packed_inj (a : Cell m) (hj : j < m) : Function.Injective (packed a hj) := by
  intro y z h
  obtain ⟨hp,he⟩ := Prod.mk.inj h
  have ht : track a y (j+1) = track a z (j+1) := by
    rw [← next a y hj,← next a z hj,he]
  funext i
  by_cases hi : i.val < m-(j+1)
  · exact congrFun hp ⟨i.val,hi⟩
  let q : Fin m := ⟨i.val-(m-(j+1)),by omega⟩
  have hq : q.val < j+1 ∧ j+1 ≤ m := by simp [q]; omega
  have hh := congrFun ht q
  simp only [track,hq,true_and,↓reduceDIte] at hh
  have ha : m-(j+1)+q.val = i.val := Nat.add_sub_of_le (by omega)
  simpa only [ha,Fin.eta] using hh

theorem congestion (g : Edge m → ℝ) (hg : ∀ e, 0 ≤ g e) (a : Cell m) (hj : j < m) :
    ∑ y, g (arc a y hj) ≤ 2^(m-(j+1)) * ∑ e, g e := by
  let F : Cell (m-(j+1)) × Edge m → ℝ := fun z => g z.2
  have hh := sum_le_sum_of_subset_of_nonneg (f := F)
    (subset_univ (univ.image (packed a hj))) (fun z _ _ => hg z.2)
  rw [sum_image (packed_inj a hj).injOn,Fintype.sum_prod_type] at hh
  simpa only [F,packed,sum_const,card_univ,size,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] using hh

end QGCT.Shift
