module

public import QGCT.Quantum.OutletCollision
public import QGCT.Quantum.RoutingProjection

/-!
# Local width including all guard costs for directed Hamiltonicity
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

open QGCT.Quantum.Surplus (logic logic_force)
open QGCT.Quantum.Escape (required first both ordered)

variable {n k t K : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
  {π : BitString n → Prop} {R : Frame C A π} {i j l : Fin n} {g h r p q : Fin C.size}
  {x y z : BitString n} {P B : Finset (Fin C.size)} {w : Wire n C.size}

open scoped Classical

namespace Fence

variable (D : R.Fence i P B)

lemma label_count : D.labels.card ≤ B.card+1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _)

def allowance (K k t : ℕ) := (t+1)+(t+1)*(k*K)+t*(k*K)+(t+t)*K+1

lemma cost (hb : R.Bound K) (hp : P.card ≤ t) (ho : B.card ≤ t)
    (hi : ∀ j ∈ D.labels, R.expense (.input j) ≤ k)
    (hg : ∀ g ∈ P, R.expense (.gate g) ≤ k) :
    (D.labels ∪ D.pins).card + 1 ≤ allowance K k t := by
  have hu : D.labels.card ≤ t+1 := D.label_count.trans (by omega)
  have h₁ : (D.labels.biUnion fun i => R.shield (.input i)).card ≤ (t+1)*(k*K) :=
    (Scope.Masking.Anchors.union_cost fun i h =>
      (R.shield_card hb _).trans (Nat.mul_le_mul_right K (hi i h))).trans
        (Nat.mul_le_mul_right _ hu)
  have h₂ : (P.biUnion fun g => R.shield (.gate g)).card ≤ t*(k*K) :=
    (Scope.Masking.Anchors.union_cost fun g h =>
      (R.shield_card hb _).trans (Nat.mul_le_mul_right K (hg g h))).trans
        (Nat.mul_le_mul_right _ hp)
  have h₃ : ((P ∪ B).biUnion R.context).card ≤ (t+t)*K :=
    (Scope.Masking.Anchors.union_cost fun g _ => hb g).trans
      (Nat.mul_le_mul_right _ ((card_union_le _ _).trans (Nat.add_le_add hp ho)))
  have h₄ : D.pins.card ≤ (t+1)*(k*K)+t*(k*K)+(t+t)*K :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add h₁ h₂)) h₃)
  have h₅ := (card_union_le _ _).trans (Nat.add_le_add hu h₄)
  unfold allowance
  omega

/-- Projecting the target for all simultaneous fillings of its guards
and boundary is incompatible with a controlled exterior. -/
theorem obstructs (hg : R.out ∉ P) (z : BitString n)
    (ha : ∀ x, Varies x z (D.labels ∪ D.pins) → π x ∧ sig C R.out x = x i) :
    False := by
  let F : R.Prepared i P B := ⟨D,z,fun x h => (ha x h).1⟩
  obtain ⟨x,y,hx,hy,_,eq⟩ := F.collision z
  have hi : i ∈ F.labels := mem_insert_self _ _
  have he (x : BitString n) : F.gate R.out x = x i := by
    rw [F.live R.keep]
    exact (ha _ (F.vary x)).2.trans (F.value x hi)
  have : F.reverse = !F.reverse :=
    ((he x).trans hx).symm.trans ((eq _ hg).trans ((he y).trans hy))
  cases v : F.reverse <;> simp [v] at this

end Fence

open QGCT.BooleanSemantics QGCT.Quantum.Switch

theorem Fence.width {m : ℕ} {C : Circuit signature (m*m) 1}
    {R : Frame C (arcInputs m) (fun _ => True)} {P B : Finset (Fin C.size)}
    {i : Fin (m*m)} (D : R.Fence i P B)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hg : R.out ∉ P) : m ≤ (D.labels ∪ D.pins).card + 1 := by
  by_contra hn
  have hi : i ∈ D.labels := mem_insert_self _ _
  obtain ⟨π,ha⟩ := Routing.full (S := D.labels ∪ D.pins) (by omega)
    (mem_union_left _ hi) (R.sub D.active)
  let z := Cslib.ForMathlib.Equiv.Perm.matrixBits π
  apply D.obstructs hg z
  intro x hx
  refine ⟨trivial,?_⟩
  have hm : mix (D.labels ∪ D.pins) x z = x := by
    funext j
    by_cases hj : j ∈ D.labels ∪ D.pins
    · simp [mix,hj]
    simp [mix,hj,hx j hj]
  have h : traceAt C x (C.outputs 0) = directedHamiltonian m x := congrFun (hc x) 0
  have hv := ha.read (Routing.separates m) x
  change directedHamiltonian m (mix (D.labels ∪ D.pins) x z) = _ at hv
  rw [hm] at hv
  rw [R.output] at h
  exact h.trans hv

end Frame
end QGCT.Quantum.Residual
