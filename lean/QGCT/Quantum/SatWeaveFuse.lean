module

public import QGCT.Quantum.SatWeaveStep

/-!
# One pending control costs two residual functions regardless of depth
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatWeave

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics
open QGCT.Quantum.SatFlow

open scoped Classical

variable {b c d a z p m n L k : ℕ}

variable {Ω : Type} {μ : Gauge Ω} {s : ℕ} {f : Signal Ω}

variable {op : signature.Op} {v : Fin (signature.Arity op) → Signal Ω}
    (D : ∀ i, Context μ s (v i))

def fused (q : Bool) := applyOp op (fun j => (D j).side q)

lemma fused_small (q : Bool) : μ.price (fused D q) ≤ load D :=
  (μ.gate _ _).trans (sum_le_sum fun j _ => (D j).small q)

lemma fused_eval {i} (hi : ∀ j, j ≠ i → (D j).links = 0) (x : Ω) :
    fused D ((D i).control x) x = applyOp op v x := by
  apply congrArg (interpretation op)
  funext j
  by_cases h : j = i
  · subst j;exact (D i).correct x
  exact congrFun ((D j).plain (hi j h) _) x

lemma step_one (h : bits D = 1) (hc : s < 2*μ.price (applyOp op v)) :
    Nonempty (Step D (applyOp op v)) := by
  obtain ⟨i,hi⟩ := single_control D h
  by_cases ht : load D ≤ s
  · let d : Context μ s (applyOp op v) :=
      ⟨(D i).control,fused D,1,load D,ht,le_rfl,fused_small D,
        fused_eval D hi,fun he => (Nat.one_ne_zero he).elim,fun _ => hc⟩
    refine ⟨⟨d,∅,fun he => (Nat.one_ne_zero he).elim,by simp,fun _ _ _ hk => hk i,
      by simp,fun _ => .inr ⟨i,rfl⟩,?_⟩⟩
    rw [value_sum,h,card_empty,Nat.mul_zero,zero_add]
    rfl
  let A := univ.image (fused D)
  have ha : A.card ≤ 2 := card_image_le.trans (by simp)
  refine raise_step D hc A (univ_nonempty.image _) (by omega) ?_ ?_ ?_
  · intro w hw
    obtain ⟨q,_,rfl⟩ := mem_image.mp hw
    exact (fused_small D q).trans (load_bound D)
  · intro x y hx hy
    rw [← fused_eval D hi x,← fused_eval D hi y,hy i]
    exact hx _ (mem_image_of_mem _ (mem_univ _))
  have := Nat.mul_le_mul_left s ha
  rw [h,Nat.mul_one]
  omega

lemma step_zero (h : bits D = 0) : Nonempty (Step D (applyOp op v)) := by
  have ht := price_zero D h
  by_cases he : μ.price (applyOp op v) ≤ s
  · apply free_step D he
    rw [value_sum,h]
    omega
  refine raise_step D (by omega) {applyOp op v} (singleton_nonempty _) (by simp) ?_ ?_ ?_
  · intro w hw
    rw [mem_singleton.mp hw]
    exact ht.trans (load_bound D)
  · exact fun x y hx _ => hx _ (mem_singleton_self _)
  rw [card_singleton,h]
  omega

lemma step_many (h : 2 ≤ bits D) (hc : s < 2*μ.price (applyOp op v)) :
    Nonempty (Step D (applyOp op v)) := by
  let A := univ.image (fun p : Fin (signature.Arity op) × Bool => (D p.1).side p.2)
  have ha : A.card ≤ 4 := by
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    have := arity_le_two op
    omega
  have hn : A.Nonempty := by
    obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show bits D ≠ 0 by omega)
    exact ⟨_,mem_image_of_mem _ (mem_univ (i,false))⟩
  refine raise_step D hc A hn ha ?_ ?_ ?_
  · intro w hw
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    exact ((D p.1).small _).trans ((D p.1).bound.trans (by omega))
  · intro x y hx hy
    exact congrArg (interpretation op) (funext fun i => (D i).from_control (hy i) (fun q =>
      hx _ (mem_image_of_mem _ (mem_univ (i,q)))))
  have := Nat.mul_le_mul_left s ha
  have := Nat.mul_le_mul_left (4*s) h
  omega

theorem exists_step (eq : f = applyOp op v) : Nonempty (Step D f) := by
  subst f
  by_cases h : bits D = 0
  · exact step_zero D h
  by_cases hc : 2*μ.price (applyOp op v) ≤ s
  · apply free_step D (by omega)
    rw [value_sum]
    have hi := Nat.mul_le_mul_left (4*s) (show 1 ≤ bits D by omega)
    omega
  by_cases ht : bits D = 1
  · exact step_one D ht (by omega)
  exact step_many D (by omega) (by omega)

end QGCT.Quantum.SatWeave
