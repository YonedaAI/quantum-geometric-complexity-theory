module

public import QGCT.Uniform.Schedule
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Mathlib.Order.Filter.Cofinite

/-!
# The involution exchanging the two ports of each trial

All unused coordinates are fixed. A condition satisfied on fixed points
and eventually on both ports holds outside a finite set of words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Equiv

namespace QGCT.Uniform

def flipPort : Perm (ℕ × Bool) where
  toFun a := (a.1,!a.2)
  invFun a := (a.1,!a.2)
  left_inv a := by simp
  right_inv a := by simp

def swap (e : Pairs) := flipPort.viaEmbedding e

variable (e : Pairs)

@[simp] theorem swap_apply (n : ℕ) (b : Bool) :
    swap e (e (n,b)) = e (n,!b) := flipPort.viaEmbedding_apply e _

theorem swap_fixed {x : Word} (h : x ∉ Set.range e) : swap e x = x :=
  flipPort.viaEmbedding_apply_of_notMem _ _ h

@[simp] theorem swap_twice (x : Word) : swap e (swap e x) = x := by
  by_cases hx : x ∈ Set.range e
  · obtain ⟨⟨n,b⟩,rfl⟩ := hx
    simp
  rw [swap_fixed _ hx, swap_fixed _ hx]

theorem port_injective (b : Bool) : Function.Injective (fun n => e (n,b)) :=
  fun _ _ h => (Prod.mk.inj (e.injective h)).1

theorem port_infinity (b : Bool) : Tendsto (fun n => e (n,b)) atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  exact (port_injective e b).tendsto_cofinite

theorem outside_finite {P : Word → Prop} (h0 : ∀ x, swap e x = x → P x)
    (h : ∀ᶠ n in atTop, ∀ b, P (e (n,b))) : ∀ᶠ x in cofinite, P x := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp h
  rw [eventually_cofinite]
  apply (((Set.finite_Iio t).prod (Set.finite_univ (α := Bool))).image e).subset
  intro x (hx : ¬ P x)
  by_cases he : x ∈ Set.range e
  · obtain ⟨⟨n,b⟩,rfl⟩ := he
    exact ⟨(n,b),⟨lt_of_not_ge fun h => hx (ht n h b),Set.mem_univ _⟩,rfl⟩
  exact False.elim (hx (h0 x (swap_fixed e he)))

theorem swap_cofinite_iff {P : Word → Prop} :
    (∀ᶠ x in cofinite, P (swap e x) ↔ P x) ↔
    (∀ᶠ n in atTop, P (e (n,false)) ↔ P (e (n,true))) := by
  constructor
  · intro h
    filter_upwards [(port_infinity e true).eventually h] with n hn
    simpa using hn
  intro h
  refine outside_finite e (fun _ he => iff_of_eq (congrArg P he)) ?_
  filter_upwards [h] with n hn
  intro b
  rw [swap_apply]
  cases b
  · exact hn.symm
  exact hn

end QGCT.Uniform
