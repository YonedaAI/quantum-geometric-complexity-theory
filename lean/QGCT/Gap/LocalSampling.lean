module

public import QGCT.Gap.LocalSquare

/-!
# Averaging nonforcing boundary events

A wire on at most two essential coordinates is ready on at most
one half of the rows. For two such wires with disjoint supports the
joint proportion is at most one quarter.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.LocalCoverage

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {n : ℕ} {f g : BooleanFunction n}

def rows (P : BitString n → Prop) := ∑ x, point (P x)

theorem rows_mono {P Q : BitString n → Prop} (h : ∀ x, P x → Q x) : rows P ≤ rows Q := by
  apply sum_le_sum
  intro x _
  by_cases he : P x
  · simp [point,he,h x he]
  simp [point,he]

@[simp] theorem rows_true (n : ℕ) : rows (fun _ : BitString n => True) = 2^n := by
  simp [rows,point,BitString]

theorem rows_le (P : BitString n → Prop) : rows P ≤ 2^n :=
  (rows_mono (P := P) (Q := fun _ => True) (fun _ _ => trivial)).trans (rows_true n).le

theorem rows_half (a : Bool) (hf : (support f).card ≤ 2) (P : BitString n → Prop)
    (hp : ∀ i ∈ support f, ∀ x, P (flipAt x i) ↔ P x) :
    2*rows (fun x => ready a f x ∧ P x) ≤ rows P := by
  by_cases he : (support f).Nonempty
  · obtain ⟨i,hi,j,hj,hs⟩ := support_pair hf he
    let q := fun x => point (ready a f x ∧ P x)
    have ht (x : BitString n) : q x + q (flipAt x i) + q (flipAt x j) +
        q (flipAt (flipAt x i) j) ≤ 2*point (P x) := by
      by_cases h : P x
      · simp only [q,hp _ hj,hp _ hi,h,and_true]
        rw [show point True = 1 by simp [point],mul_one]
        exact square_count a hs x
      simp [q,hp _ hj,hp _ hi,h,point]
    have hu := sum_le_sum (s := univ) (fun x _ => ht x)
    have hh : ∑ x, q (flipAt (flipAt x i) j) = ∑ x, q x :=
      (flip_sum i (fun y => q (flipAt y j))).trans (flip_sum j q)
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hh,flip_sum i q,flip_sum j q,
      ← mul_sum] at hu
    change 2*(∑ x, q x) ≤ ∑ x, point (P x)
    omega
  have hz (x : BitString n) : ¬ ready a f x := by
    rintro ⟨_,i,hi⟩
    exact he ⟨i,mem_support.mpr ⟨x,hi⟩⟩
  simp [rows,point,hz]

theorem ready_half (a : Bool) (hf : (support f).card ≤ 2) :
    2*rows (ready a f) ≤ 2^n := by
  simpa using rows_half a hf (fun _ => True) (by simp)

def jointRows (a : Bool) (f g : BooleanFunction n) := rows (fun x => ready a f x ∧ ready a g x)

theorem joint_comm (a : Bool) (f g : BooleanFunction n) : jointRows a f g = jointRows a g f := by
  simp only [jointRows,and_comm]

theorem joint_half (a : Bool) (hf : (support f).card ≤ 2) (g : BooleanFunction n) :
    2*jointRows a f g ≤ 2^n :=
  (Nat.mul_le_mul_left 2 (rows_mono (fun _ h => h.1))).trans (ready_half a hf)

theorem joint_quarter (a : Bool) (hf : (support f).card ≤ 2) (hg : (support g).card ≤ 2)
    (he : Disjoint (support f) (support g)) : 4*jointRows a f g ≤ 2^n := by
  have h₁ : 2*jointRows a f g ≤ rows (ready a g) := rows_half a hf _ fun i hi =>
    ready_eq a (disjoint_left.mp he hi)
  have h₂ := ready_half a hg
  omega

end QGCT.Gap.Slices.LocalCoverage
