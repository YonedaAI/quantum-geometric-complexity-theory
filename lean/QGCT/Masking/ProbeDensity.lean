module

public import QGCT.Masking.ProbeContrast

/-!
# A density bound independent of the moment order

Fix all multiplicities off the separating path. At least one assignment
on the path, with multiplicities in the range zero through four, detects
the discrepancy. Only the number of path vertices enters the bound.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

namespace Positions.Stencil

variable {X : Type*} [Fintype X] [DecidableEq X] {d k t : ℕ}

def integer (w : X → Fin 5) (x : X) : ℤ := (w x).val

theorem extension (z : Fin (d+1) ↪ X) (r : X → Bool)
    (S : Finset (X → Bool)) (c : (X → Bool) → ℤ)
    (hd : 0 < d) (ht : d ≤ t) (hr : r ∈ S) (hc : c r ≠ 0)
    (hi : ∀ s ∈ S, s ≠ r → ∃ i, step z r s i = 0)
    (u : ↥(vertices z)ᶜ → Fin 5) :
    ∃ w : X → Fin 5, (∀ x : ↥(vertices z)ᶜ, w x.val = u x) ∧
      evaluate t S c (integer w) ≠ 0 := by
  let b (x : X) : ℤ := if h : x ∈ (vertices z)ᶜ then (u ⟨x,h⟩).val else 2
  obtain ⟨σ,hσ⟩ := detect z r b S c hd ht hr hc hi
  let v := b + adjust z r σ
  have off (x : ↥(vertices z)ᶜ) : v x.val = ((u x).val:ℤ) := by
    simp only [v,b,Pi.add_apply,dite_eq_left x.property,
      adjust_off z r σ (mem_compl.mp x.property),add_zero]
  have hv (x : X) : 0 ≤ v x ∧ v x < 5 := by
    by_cases hx : x ∈ (vertices z)ᶜ
    · rw [off ⟨x,hx⟩]
      omega
    have hh := abs_le.mp (adjust_bound z r σ x)
    simp only [v,Pi.add_apply,b,dite_eq_right hx]
    omega
  let w (x : X) : Fin 5 := ⟨(v x).toNat,by have := hv x;omega⟩
  have he : integer w = v := funext fun x => Int.toNat_of_nonneg (hv x).1
  refine ⟨w,fun x => Fin.ext ?_,by rw [he];exact hσ⟩
  change (v x.val).toNat = _
  rw [off]
  simp

theorem density {S : Finset (X → Bool)} (hs : 1 < S.card) (hk : S.card ≤ 2^k)
    (a : X) (ha : ∀ r ∈ S, r a = false) (c : (X → Bool) → ℤ)
    (hc : ∀ r ∈ S, c r ≠ 0) (ht : k ≤ t) :
    Fintype.card (X → Fin 5) ≤ 5^(k+1) *
      #{w : X → Fin 5 | evaluate t S c (integer w) ≠ 0} := by
  obtain ⟨d,hd,hle,z,r,hr,hi⟩ := path hs hk a ha
  choose w hw he using extension z r S c hd (hle.trans ht) hr (hc _ hr) hi
  have hj : Function.Injective w := by
    intro u v h
    funext x
    exact (hw u x).symm.trans ((congrFun h x.val).trans (hw v x))
  let good := univ.filter fun w : X → Fin 5 => evaluate t S c (integer w) ≠ 0
  have hn : (univ : Finset (↥(vertices z)ᶜ → Fin 5)).card ≤ good.card :=
    card_le_card_of_injOn w (fun u _ => mem_filter.mpr ⟨mem_univ _,he u⟩) hj.injOn
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl,vertices_card] at hn
  apply le_trans _ (Nat.mul_le_mul_left _ hn)
  rw [Fintype.card_fun,Fintype.card_fin,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Positions.Stencil

end QGCT.Masking
