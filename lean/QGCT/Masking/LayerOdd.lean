module

public import QGCT.Masking.LayerSharp

/-!
# A single odd tensor sees the parity of the whole table

Every odd order sees the mean. Two balanced tables have identical
odd tensors at every order, while a hidden point on n−1 bits can
alter any prescribed positive degree strictly below n.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise Rigidity

namespace Layers

variable {n d r : ℕ} {f g : BooleanFunction n}

def Same (f g : BooleanFunction n) (d : ℕ) :=
  ∀ xs : Fin d → BitString n, moment f xs = moment g xs

theorem one_of_odd (hd : Odd d) (h : Same f g d) : Agreement f g 1 := by
  intro m hm xs
  rcases (show m = 0 ∨ m = 1 by omega) with rfl|rfl
  · simp [moment]
  obtain ⟨j,hj⟩ := hd
  have he : d = 1+2*j := by omega
  clear hj
  subst d
  have hh := h (Fin.append xs (fun _ : Fin (2*j) => fun _ => false))
  rw [← zmoment_cast,← zmoment_cast] at hh ⊢
  simpa only [zmoment_extend] using hh

theorem odd_pair (hr : 0 < r) (hn : r < n) :
    ∃ f g : BooleanFunction n, Low (r+1) f ∧ Low (r+1) g ∧
      (∀ d, Odd d → Same f g d) ∧ ¬ Low r (combine f g) := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show s+1+1 ≤ n from hn)
  let u := point (origin (s+1))
  let v := emptyTable (s+1)
  refine ⟨_,_,((all_low u).balance).pad p,((all_low v).balance).pad p,?_,?_⟩
  · intro d hd xs
    rw [moment_pad,moment_pad,balanced_odd _ hd,balanced_odd _ hd]
  intro h
  have hh := unbalance (f := u) (g := v) (unpad p h)
  have he : combine u v = u := by funext; simp [combine,v,emptyTable]
  rw [he] at hh
  exact point_not_low _ hh

theorem odd_iff (n r : ℕ) (hd : Odd d) :
    Determines (n := n) r (fun f g => Same f g d) ↔ r = 0 ∨ n ≤ r := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨f,g,_,hg,hs,he⟩ := odd_pair (Nat.pos_of_ne_zero hn.1) hn.2
    exact he (h f g hg (hs _ hd))
  intro h f g hg ha
  apply (agreement_iff n 1 r).mpr _ _ _ hg (one_of_odd hd ha)
  unfold Cutoff
  rcases h with rfl|h₁
  · simp
  omega

theorem tensor_iff (n d : ℕ) (hr : 0 < r) :
    Determines (n := n) r (fun f g => Same f g d) ↔
      (if Even d then Cutoff n d r else n ≤ r) := by
  split
  next he =>
    obtain ⟨k,rfl⟩ := even_iff_exists_two_mul.mp he
    exact even_iff n k hr
  next he =>
    rw [odd_iff n r ((Nat.even_or_odd d).resolve_left he)]
    omega

end Layers

end QGCT.Masking
