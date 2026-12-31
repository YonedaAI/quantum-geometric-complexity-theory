module

public import QGCT.Masking.NoiseLowRepair

/-!
# Degree controls exact Boolean circuit size

Introduce the coordinates one by one. The correction for a newly
introduced coordinate uses a lower-degree difference and five gates.
For degree at most r the resulting bound is 6(n+1)^r−5.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments
open Cslib.Circuits.Boolean (interpretation)

namespace Noise

variable {n k r q : ℕ} {f g : BooleanFunction n} {ε : ℝ}

theorem clip_insert (f : BooleanFunction n) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    (fun x => f (clip (insert i S) x)) =
      fun x => f (clip S x) ^^ (x i && diff f (oneBit i) (clip S x)) := by
  funext x
  cases hx : x i
  · have hh : clip (insert i S) x = clip S x := by
      funext j
      by_cases hj : j = i <;> simp [clip,hj,hx,hi]
    simp [hh]
  have hh : clip (insert i S) x = shift (oneBit i) (clip S x) := by
    funext j
    by_cases hj : j = i <;> simp [clip,hj,hx,hi,shift,oneBit]
  simp [hh,diff,combine,translates]

theorem clip_cost (f : BooleanFunction n) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S) :
    size (fun x => f (clip (insert i S) x)) ≤
      size (fun x => f (clip S x)) + size (fun x => diff f (oneBit i) (clip S x)) + 5 := by
  let u := fun x => f (clip S x)
  let v := fun x => diff f (oneBit i) (clip S x)
  let w := fun x : BitString n => x i
  have hw : size w ≤ 0 := (Synthesis.of_mem (s := inputs n) (f := w) ⟨i,rfl⟩).complexity_le
  have he : size (fun x => w x && v x) ≤ size v + 1 :=
    (Boolean.complexity_and_le w v).trans (by change size w + size v + 1 ≤ _;omega)
  rw [clip_insert f S i hi]
  apply (Boolean.complexity_xor_le u (fun x => w x && v x)).trans
  change size u + size (fun x => w x && v x) + 4 ≤ size u + size v + 5
  omega

theorem Low.clip (h : Low (r+1) f) (S : Finset (Fin n)) :
    size (fun x => f (Noise.clip S x)) + 5 ≤ 6 * (#S+1)^r := by
  induction S using Finset.induction_on generalizing f r with
  | empty =>
    have he : (fun x => f (Noise.clip ∅ x)) = fun _ => f (origin n) := by
      funext x
      exact congrArg f (funext fun i => by simp [Noise.clip,origin])
    rw [he]
    have hh : size (fun _ : BitString n => f (origin n)) ≤ 1 :=
      (Synthesis.const (s := inputs n) _).complexity_le
    simpa using Nat.add_le_add_right hh 5
  | @insert i S hi ih =>
    cases r with
    | zero =>
      have he : (fun x => f (Noise.clip (insert i S) x)) = fun _ => f (origin n) :=
        funext fun _ => h.constant _
      rw [he]
      have hh : size (fun _ : BitString n => f (origin n)) ≤ 1 :=
        (Synthesis.const (s := inputs n) _).complexity_le
      simpa using Nat.add_le_add_right hh 5
    | succ r =>
      rw [card_insert_of_notMem hi]
      have hh := ih h
      have ht := ih (f := diff f (oneBit i)) (r := r) (h _)
      have hc := clip_cost f S i hi
      apply le_trans _ (show 6 * (#S+1)^(r+1) + 6 * (#S+1)^r ≤ 6 * (#S+1+1)^(r+1) by
        rw [pow_succ,pow_succ]
        have he := Nat.pow_le_pow_left (Nat.le_succ (#S+1)) r
        exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right
          (#S+1+1) he)))
      omega

theorem Low.size (h : Low (r+1) f) : size f + 5 ≤ 6 * (n+1)^r := by
  have he (x : BitString n) : Noise.clip univ x = x := by funext; simp
  simpa [he] using h.clip univ

theorem EvenClose.low_cost (h : EvenClose f g (2^r*k) ε) (hg : Low (r+2) g)
    (hk : 0 < k) (he : ε ≤ 1/2) (hq : ε * 2^n ≤ (k:ℝ)*q)
    (hs : 0 < r → 2^(r-1) * (3*q) < 2^n) :
    size f ≤ size g + 6 * (n+1)^r + q * (2*n+2) + 4 := by
  obtain ⟨p,hp,hd⟩ := h.correct hg hk he hq hs
  have ht : size (combine g p) ≤ size g + size p + 4 := Boolean.complexity_xor_le _ _
  have hu := hp.size
  have hx := edits_cost f (combine g p)
  have hh := Nat.mul_le_mul_right (2*n+2) hd
  omega

end Noise

end QGCT.Masking
