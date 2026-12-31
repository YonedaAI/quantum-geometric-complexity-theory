module

public import QGCT.Pairing.Transfer

/-!
# Separation rank for polynomial combinations of trace products
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.TraceRank

variable {X Y : Type*} {f g : X → Y → ℂ} {k l : ℕ}
open Langlands.Arithmetic Alignment Pairing

/-- A sum of at most k products of a left and a right function. -/
def Width (f : X → Y → ℂ) (k : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ k ∧
    ∃ (u : I → X → ℂ) (v : I → Y → ℂ), ∀ x y, f x y = ∑ i, u i x * v i y

theorem Width.mono (hf : Width f k) (hk : k ≤ l) : Width f l := by
  obtain ⟨I,hi,hu,h⟩ := hf
  exact ⟨I,hi,hu.trans hk,h⟩

theorem Width.replace (hf : Width f k) (h : ∀ x y, f x y = g x y) : Width g k := by
  rwa [← show f = g from funext fun x => funext (h x)]

theorem atom (u : X → ℂ) (v : Y → ℂ) : Width (fun x y => u x * v y) 1 :=
  ⟨Unit,inferInstance,by simp,fun _ => u,fun _ => v,by simp⟩

theorem const (c : ℂ) : Width (fun (_ : X) (_ : Y) => c) 1 := by
  simpa using atom (fun _ : X => c) (fun _ : Y => 1)

theorem Width.scale (hf : Width f k) (c : ℂ) :
    Width (fun x y => c * f x y) k := by
  obtain ⟨I,hi,hu,u,v,h⟩ := hf
  refine ⟨I,hi,hu,fun i x => c * u i x,v,?_⟩
  intro x y
  simp only [h, mul_sum,mul_assoc]

theorem Width.add (hf : Width f k) (hg : Width g l) :
    Width (fun x y => f x y + g x y) (k+l) := by
  obtain ⟨I,hi,hu,u,v,h⟩ := hf
  obtain ⟨J,hj,hw,w,z,h'⟩ := hg
  refine ⟨I ⊕ J,inferInstance,by rw [Fintype.card_sum]; omega,Sum.elim u w,Sum.elim v z,?_⟩
  intro x y
  simp [h,h',Fintype.sum_sum_type]

theorem Width.mul (hf : Width f k) (hg : Width g l) :
    Width (fun x y => f x y * g x y) (k*l) := by
  obtain ⟨I,hi,hu,u,v,h⟩ := hf
  obtain ⟨J,hj,hw,w,z,h'⟩ := hg
  refine ⟨I × J,inferInstance,by rw [Fintype.card_prod]; exact Nat.mul_le_mul hu hw,
    fun p x => u p.1 x * w p.2 x,fun p y => v p.1 y * z p.2 y,?_⟩
  intro x y
  simp only [h,h',Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem add_many {I : Type*} (U : Finset I) (a : I → X → Y → ℂ)
    (h : ∀ i ∈ U, Width (a i) k) :
    Width (fun x y => ∑ i ∈ U, a i x y) (U.card*k) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨Empty,inferInstance,by simp,fun _ _ => 0,fun _ _ => 0,by simp⟩
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi,Nat.add_mul,one_mul,add_comm]
    simpa only [sum_insert hi] using (h i (mem_insert_self _ _)).add
      (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem identity [Fintype X] [DecidableEq X]
    (h : Width (fun x y : X => if x = y then 1 else 0) k) : Fintype.card X ≤ k := by
  obtain ⟨I,hi,hu,u,v,h⟩ := h
  let U := Matrix.of fun x i => u i x
  let V := Matrix.of v
  have e : (1 : Matrix X X ℂ) = U * V := by
    ext x y
    rw [Matrix.one_apply]
    exact h x y
  rw [← Matrix.rank_one (R := ℂ),e]
  exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_card_width _).trans hu)
end QGCT.TraceRank
