module

public import QGCT.Cycles.LineRows

/-!
# A simultaneous chain realization by all the cut ranks

States are indexed by the remaining suffix length. The transition
at each bit is linear on the residual rows, and all choices of
internal states are contracted in one product.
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

abbrev State (F : List Bool → K) (n m : ℕ) :=
  (i : Fin (m+1)) → Fin (width F n i.val)

def init (F : List Bool → K) (n : ℕ) := (start F n).choose

def step (F : List Bool → K) (n m : ℕ) (b : Bool) (z : Fin (width F n (m+1))) :=
  (advance F n m b z).choose

def stop (F : List Bool → K) (n : ℕ) (z : Fin (width F n 0)) :=
  (frame F n 0).row z (fun _ => false)

def trace (x : Config m) (s : State F n m) :=
  ∏ i : Fin m, step F n i.val (x i.rev) (s i.succ) (s i.castSucc)

def flow (x : Config m) (A : Fin (width F n m) → K) :=
  ∑ s : State F n m, A (s (Fin.last m)) * trace x s * stop F n (s 0)

def unwrap (F : List Bool → K) (n m : ℕ) :
    Fin (width F n (m+1)) × State F n m ≃ State F n (m+1) :=
  Fin.snocEquiv (fun i : Fin (m+2) => Fin (width F n i.val))

theorem unwrap_last (z : Fin (width F n (m+1))) (s : State F n m) :
    unwrap F n m (z,s) (Fin.last (m+1)) = z :=
  Fin.snoc_last (α := fun i : Fin (m+2) => Fin (width F n i.val)) z s

theorem unwrap_earlier (z : Fin (width F n (m+1))) (s : State F n m) (i : Fin (m+1)) :
    unwrap F n m (z,s) i.castSucc = s i :=
  Fin.snoc_castSucc (α := fun i : Fin (m+2) => Fin (width F n i.val)) z s i

theorem trace_next (x : Config (m+1)) (z : Fin (width F n (m+1))) (s : State F n m) :
    trace x (unwrap F n m (z,s)) =
      trace (Fin.tail x) s * step F n m (x 0) z (s (Fin.last m)) := by
  rw [trace,Fin.prod_univ_castSucc,Fin.rev_last]
  apply congrArg₂ (· * ·)
  · refine prod_congr rfl (fun i _ => ?_)
    rw [Fin.rev_castSucc,unwrap_earlier]
    exact congrArg (fun t => step F n i.val (x i.rev.succ) t (s i.castSucc))
      (unwrap_earlier z s i.succ)
  change step F n m (x 0) (unwrap F n m (z,s) (Fin.last (m+1)))
    (unwrap F n m (z,s) (Fin.last m).castSucc) = _
  rw [unwrap_last,unwrap_earlier]

theorem flow_next (x : Config (m+1)) (A : Fin (width F n (m+1)) → K) :
    flow (F := F) (n := n) x A =
      ∑ z, A z * flow (F := F) (n := n) (Fin.tail x) (step F n m (x 0) z) := by
  rw [flow,← (unwrap F n m).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl (fun z _ => ?_)
  rw [flow,mul_sum]
  refine sum_congr rfl (fun s _ => ?_)
  have hz : unwrap F n m (z,s) 0 = s 0 := unwrap_earlier z s 0
  rw [trace_next,unwrap_last,hz]
  ac_rfl

theorem flow_base (x : Config 0) (A : Fin (width F n 0) → K) :
    flow (F := F) (n := n) x A = ∑ z, A z * (frame F n 0).row z x := by
  let e : Fin (width F n 0) ≃ State F n 0 :=
    { toFun := fun i j => by
        have h : j = 0 := Fin.ext (by simp)
        subst j
        exact i
      invFun := fun s => s 0
      left_inv := fun _ => rfl
      right_inv := by
        intro s
        funext j
        obtain rfl : j = 0 := Fin.ext (by simp)
        rfl }
  have hx : x = fun _ => false := Subsingleton.elim _ _
  rw [flow,← e.sum_comp]
  refine sum_congr rfl (fun z _ => ?_)
  rw [trace,Fintype.prod_empty,mul_one,hx]
  rfl

theorem flow_eval (hm : m ≤ n) (x : Config m) (A : Fin (width F n m) → K) :
    flow (F := F) (n := n) x A = ∑ z, A z * (frame F n m).row z x := by
  induction m with
  | zero => exact flow_base ..
  | succ m ih =>
    rw [flow_next]
    refine sum_congr rfl (fun z _ => congrArg (A z * ·) ?_)
    rw [ih (by omega)]
    exact (((advance F n m (x 0) z).choose_spec hm (Fin.tail x)).symm.trans
      (congrArg ((frame F n (m+1)).row z) (Fin.cons_self_tail x)))

theorem chain (F : List Bool → K) (n : ℕ) (x : Config n) :
    flow (F := F) (n := n) x (init F n) = F (List.ofFn x) :=
  (flow_eval le_rfl x (init F n)).trans ((start F n).choose_spec x).symm


end Line

end QGCT.Cycles
