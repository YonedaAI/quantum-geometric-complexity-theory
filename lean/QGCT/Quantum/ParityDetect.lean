module

public import QGCT.Quantum.ParityChain

/-!
# A single changed bit is visible throughout its prefix interval
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable [NeZero n]

private lemma at_nat (hk : k < n) : (Fin.ofNat n k).val = k := Nat.mod_eq_of_lt hk

lemma scan_equal (hk : k ≤ n) (he : ∀ i : Fin n, i.val < k → x i = y i) :
    scan x k = scan y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan,scan,ih (by omega) (fun i h => he i (by omega)),
      he _ (show (Fin.ofNat n k).val < k+1 from by rw [at_nat hk];omega)]

lemma scan_detect (hk : k ≤ n) (i : Fin n) (hi : i.val < k) (hne : x i ≠ y i)
    (he : ∀ j : Fin n, j.val < k → j ≠ i → x j = y j) : scan x k ≠ scan y k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan,scan]
    by_cases h : i.val = k
    · have hi' : Fin.ofNat n k = i := Fin.ext ((at_nat hk).trans h.symm)
      have ho := scan_equal (x:=x) (y:=y) (k:=k) (by omega)
        (fun j h' => he j (by omega) (by intro e;subst j;omega))
      rw [hi',ho]
      cases hy : scan y k <;> cases hx : x i <;> cases hz : y i <;> simp_all
    have hu := ih (by omega) (by omega) (fun j h' => he j (by omega))
    have h' : Fin.ofNat n k ≠ i := fun e =>
      h ((congrArg Fin.val e.symm).trans (at_nat hk))
    rw [he _ (by rw [at_nat hk];omega) h']
    cases hx : scan x k <;> cases hy : scan y k <;> cases hz : y (Fin.ofNat n k) <;> simp_all

lemma gate_position {i j : ℕ} (hi : i < n) (hj : j < n) (he : gate n i = gate n j) : i = j := by
  have hv := congrArg Fin.val he
  simp only [gate,min_eq_left (show i+1 ≤ n from hi),min_eq_left (show j+1 ≤ n from hj)] at hv
  omega

end QGCT.Quantum.Parity
