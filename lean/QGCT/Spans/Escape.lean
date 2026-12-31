module

public import QGCT.Spans.Algebra
public import QGCT.Spans.Metric

/-!
# A nonzero multiplication defect is seen in at least a quarter of pairs
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Spans

open Locality Cuts

variable {n m k d : ℕ} {R : Finset (BitString n)}
variable {I : Type*} [Fintype I] {C D : Code n} {g f : BooleanFunction n}

def out (C : Code n) (R : Finset (BitString n)) (f : BooleanFunction n) : ℝ :=
  if C.Fits R f then 0 else 1

theorem out_pos (C : Code n) (R : Finset (BitString n)) (f : BooleanFunction n) :
    0 ≤ out C R f := by unfold out; split <;> norm_num

theorem out_add (C : Code n) (R : Finset (BitString n)) (f g : BooleanFunction n) :
    out C R (plus f g) ≤ out C R f + out C R g := by
  by_cases hf : C.Fits R f
  · by_cases hg : C.Fits R g
    · simp [out,hf,hg,fits_plus hf hg]
    simp [out,hf,hg]; split <;> norm_num
  unfold out
  split <;> split <;> norm_num

theorem mean_twice (C : Code n) (f : C.words → ℝ) (x : C.words) (a : ℝ)
    (h : ∀ y, a ≤ f (C.shift x y) + f y) : a ≤ 2 * (draw C).mean f := by
  have hh := (draw C).mono h
  rw [Law.const,Law.add,move] at hh
  linarith

def linearChance (C : Code n) (R : Finset (BitString n)) :=
  (flat n).mean (fun x => out C R x.val)

def pairChance (C : Code n) (R : Finset (BitString n)) :=
  (draw C).mean (fun x => (draw C).mean (fun y => out C R (bitAnd x.val y.val)))

theorem linear_experiment (C : Code n) (R : Finset (BitString n)) (i : Fin n) :
    out C R (lit i) ≤ 2 * linearChance C R := by
  refine mean_twice (linear n) (fun x => out C R x.val) ⟨_,basic i⟩ _ ?_
  intro y
  change _ ≤ out C R (plus (lit i) y.val) + _
  simpa only [cancel] using out_add C R (plus (lit i) y.val) y.val

theorem left_bitAnd (a b f : BooleanFunction n) :
    bitAnd (plus a b) f = plus (bitAnd a f) (bitAnd b f) := by
  funext x
  simp only [bitAnd,plus]
  cases a x <;> cases b x <;> cases f x <;> rfl

theorem right_bitAnd (f a b : BooleanFunction n) :
    bitAnd f (plus a b) = plus (bitAnd f a) (bitAnd f b) := by
  funext x
  simp only [bitAnd,plus]
  cases a x <;> cases b x <;> cases f x <;> rfl

theorem products (C : Code n) (R : Finset (BitString n)) (x y : C.words) :
    out C R (bitAnd x.val y.val) ≤ 4 * pairChance C R := by
  have hh := mean_twice C (fun u => out C R (bitAnd u.val y.val)) x
    (out C R (bitAnd x.val y.val)) (fun u => by
      change _ ≤ out C R (bitAnd (plus x.val u.val) y.val) + _
      rw [left_bitAnd]
      simpa only [cancel] using out_add C R
        (plus (bitAnd x.val y.val) (bitAnd u.val y.val)) (bitAnd u.val y.val))
  have ht (u : C.words) := mean_twice C (fun v => out C R (bitAnd u.val v.val)) y
    (out C R (bitAnd u.val y.val)) (fun v => by
      change _ ≤ out C R (bitAnd u.val (plus y.val v.val)) + _
      rw [right_bitAnd]
      simpa only [cancel] using out_add C R
        (plus (bitAnd u.val y.val) (bitAnd u.val v.val)) (bitAnd u.val v.val))
  have hv := (draw C).mono ht
  rw [Law.scale] at hv
  unfold pairChance
  linarith only [hh,hv]

end QGCT.Spans
