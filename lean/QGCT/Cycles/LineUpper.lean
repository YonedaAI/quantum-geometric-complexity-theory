module

public import QGCT.Cycles.LineRate
public import QGCT.Cycles.LineRamp

/-!
# A line diagram attaining the cut bound simultaneously

Two auxiliary endpoints carry the initial and terminal row vectors.
The state at suffix length m runs on the edge with indices n−m and
n−m+1 in the prescribed grid.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset
open scoped Classical

namespace QGCT.Cycles

namespace Line
open QGCT.TensorPricing

variable {n m k : ℕ} {K : Type*} [Field K] {F : List Bool → K}

abbrev Station (n : ℕ) := Bool ⊕ Fin n

def src (i : Fin (n+1)) : Station n :=
  Fin.cases (motive := fun _ => Station n) (.inl true) Sum.inr i

def dst (i : Fin (n+1)) : Station n :=
  Fin.lastCases (motive := fun _ => Station n) (.inl false) Sum.inr i

def position (g : ℕ → ℝ) : Station n → ℝ
  | .inl false => g 0
  | .inl true => g (n+1)
  | .inr i => g (n-i.val)

def train (F : List Bool → K) (n : ℕ) : Diagram (Station n) (Fin (n+1)) K n where
  root := .inl false
  port := fun i => .inr i.rev
  src := src
  dst := dst
  dim := fun i => width F n i.val
  positive := fun i => width_pos _ _ _
  node := fun v x s => match v with
    | .inl false => init F n (s (Fin.last n))
    | .inl true => stop F n (s 0)
    | .inr i => step F n i.val (x i.rev) (s i.succ) (s i.castSucc)
  locality := by
    rintro (b|i) x y u w hx hs
    · cases b
      · exact congrArg (init F n) (hs _ (Or.inr Fin.lastCases_last))
      exact congrArg (stop F n) (hs _ (Or.inl Fin.cases_zero))
    change step F n i.val (x i.rev) (u i.succ) (u i.castSucc) =
      step F n i.val (y i.rev) (w i.succ) (w i.castSucc)
    rw [hx i.rev (by simp),hs _ (Or.inl (Fin.cases_succ i)),
      hs _ (Or.inr (Fin.lastCases_castSucc i))]

theorem train_realizes (F : List Bool → K) (n : ℕ) : (train F n).realizes F := by
  intro x
  rw [← chain F n x,Diagram.contract,flow]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.prod_sum_type,Fintype.prod_bool]
  let t : State F n n := s
  let T := Line.trace (F := F) (n := n) x t
  change stop F n (t 0) * init F n (t (Fin.last n)) * T =
    init F n (t (Fin.last n)) * T * stop F n (t 0)
  ac_rfl

variable (g : ℕ → ℝ)

theorem position_src (i : Fin (n+1)) :
    position g (src i) = g (n-i.val+1) := by
  cases i using Fin.cases with
  | zero => simp [position,src]
  | succ i =>
    simp only [src,Fin.cases_succ,position,Fin.val_succ]
    congr 1
    omega

theorem position_dst (i : Fin (n+1)) :
    position g (dst i) = g (n-i.val) := by
  cases i using Fin.lastCases with
  | last => simp [position,dst]
  | cast i => simp [position,dst]

theorem position_dist (hg : Monotone g) (i : Fin (n+1)) :
    dist (position g (src i)) (position g (dst i)) = gap g (n-i.val) := by
  rw [position_src,position_dst,Real.dist_eq]
  exact abs_of_nonneg (gap_nonneg g hg _)

theorem train_cost (hg : Monotone g) (η : Rate) (F : List Bool → K) (n : ℕ) :
    (train F n).cost η (position g) = weighted g η F n := by
  let f := fun i => gap g i * η.pay (slice F i (n-i)).rank
  change (∑ i : Fin (n+1), dist (position g (src i)) (position g (dst i)) *
    η.pay (width F n i.val)) = ∑ i ∈ range (n+1), f i
  rw [← sum_range_reflect f,← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [position_dist g hg,width,η.idle]
  simp only [f,Nat.add_sub_cancel]
  rw [show n-(n-i.val) = i.val by omega]


end Line

end QGCT.Cycles
