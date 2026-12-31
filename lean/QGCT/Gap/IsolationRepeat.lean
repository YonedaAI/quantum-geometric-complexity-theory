module

public import QGCT.Gap.IsolationLift

/-!
# An arbitrary number of independent outputs

Each additional output costs exactly ten gates under
unrestricted sharing. A batch saves at least one gate
for every two copies and every additional output. The
full savings of the original pool remain available.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

theorem count (e : Vertex ⊕ Fin r ≃ Fin n) (U : Pool r) :
    (augment e U).ncard = U.ncard + 1 := by
  have he : Function.Injective (fun g : Wire r => g ∘ right e) := by
    intro f g h
    funext a
    simpa only [Function.comp_apply,right_install] using congrFun h (install e (ground 7) a)
  have hh : seven ∘ left e ∉ extend e U := by
    rintro ⟨f,_,h⟩
    have h₁ := congrFun h (install e (point 3) (ground r))
    have h₂ := congrFun h (install e (line 6 3) (ground r))
    simp only [Function.comp_apply,right_install,left_install] at h₁ h₂
    exact (by decide : seven (point 3) ≠ seven (line 6 3)) (h₁.symm.trans h₂)
  rw [augment,Set.singleton_union,Set.ncard_insert_of_notMem hh,extend,Set.ncard_image_of_injective U he]

def many (U : Pool r) : (m : ℕ) → Pool (r+7*m)
  | 0 => U
  | m+1 => augment ((Equiv.sumComm Vertex (Fin (r+7*m))).trans (finSumFinEquiv (m:=r+7*m) (n:=7))) (many U m)

theorem many_count (U : Pool r) (m : ℕ) : (many U m).ncard = U.ncard + m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [many,count,ih,Nat.add_assoc]

theorem many_exact (U : Pool r) (m : ℕ) :
    poolCost (many U m) = poolCost U + 10*m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [many,exact,ih,Nat.mul_succ,Nat.add_assoc]

theorem many_resources (U : Pool r) (m k b t : ℕ) :
    Resources (many U m) (k+10*m) (b+10*m) t ↔ Resources U k b t := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [many,Nat.mul_succ 10 m,← Nat.add_assoc k,← Nat.add_assoc b,resources,ih]

theorem many_batch (U : Pool r) (m N : ℕ) :
    batchCost (many U m) N + m*(N/2) ≤ batchCost U N + N*(10*m) := by
  induction m with
  | zero => simp [many]
  | succ m ih =>
    let e := (Equiv.sumComm Vertex (Fin (r+7*m))).trans (finSumFinEquiv (m:=r+7*m) (n:=7))
    have hb := batch e (many U m) N
    change batchCost (augment e (many U m)) N + _ ≤ _
    rw [Nat.succ_mul m (N/2),Nat.mul_succ 10 m,Nat.mul_add N (10*m) 10]
    omega

theorem many_price (U : Pool r) (m : ℕ) :
    maximumPrice (many U m) ≤ maximumPrice U + (19*(m:ℝ))/2 := by
  induction m with
  | zero => simp [many]
  | succ m ih =>
    rw [many,Nat.cast_succ]
    apply (price _ _).trans
    linarith only [ih]

theorem many_gap (U : Pool r) (m : ℕ) :
    maximumPrice (many U m) + (poolCost U:ℝ) + (m:ℝ)/2 ≤
      (poolCost (many U m):ℝ) + maximumPrice U := by
  rw [many_exact]
  push_cast
  linarith only [many_price U m]

theorem transfer (U : Pool r) (m : ℕ) :
    ∃ T : Pool (r+7*m), T.ncard = U.ncard + m ∧ poolCost T = poolCost U + 10*m ∧
    (∀ k b t, Resources T (k+10*m) (b+10*m) t ↔ Resources U k b t) ∧
    (∀ N, batchCost T N + m*(N/2) ≤ batchCost U N + N*(10*m)) ∧
    maximumPrice T ≤ maximumPrice U + (19*(m:ℝ))/2 :=
  ⟨many U m,many_count U m,many_exact U m,many_resources U m,many_batch U m,many_price U m⟩

end QGCT.Gap.PairTests.Isolation
