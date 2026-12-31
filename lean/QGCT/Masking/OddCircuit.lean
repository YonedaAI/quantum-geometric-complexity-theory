module

public import QGCT.Masking.Convolution
public import QGCT.Masking.OddSamples
public import QGCT.Masking.WitnessCost

/-!
# Horner circuits for an odd-power mask

Square the address once, evaluate the polynomial at the square, then
multiply by the original address. A power basis gives a circuit linear
in the coefficient count and quadratic in the word width. Restriction
to zero coefficients recovers the hidden table.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits
open Cslib.Circuits.Boolean (interpretation)

variable {n m k : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]
    (b : BinaryBasis m K) {s : Set (BooleanFunction n)}

theorem synthesis_power_evaluate (hb : IsPower b) (y : BitString n → K)
    (hy : wires b y ⊆ s) (z : Fin (k+1) → BitString n → K)
    (hz : ∀ i, wires b (z i) ⊆ s) :
    Synthesis interpretation s (wires b (fun x => evaluate (fun j => z j x) (y x)))
      (k * (productCost m + 4*m)) := by
  induction k with
  | zero =>
    have he : (fun x => evaluate (fun j => z j x) (y x)) = z 0 := by
      funext x
      simp [evaluate]
    rw [he,zero_mul]
    exact Synthesis.of_subset (hz 0)
  | succ k ih =>
    let u (x : BitString n) := evaluate (fun j : Fin (k+1) => z j.succ x) (y x)
    have hu : Synthesis interpretation s (wires b u) (k * (productCost m + 4*m)) :=
      ih (fun j => z j.succ) (fun j => hz j.succ)
    have hm := synthesis_product b hb (u := u) (s := s ∪ wires b u)
      Set.subset_union_right (hy.trans Set.subset_union_left)
    have hh := hu.trans (hm.trans (synthesis_add b (u := fun x => u x * y x)
      Set.subset_union_right ((hz 0).trans (Set.subset_union_left.trans Set.subset_union_left))))
    have he : (fun x => evaluate (fun j => z j x) (y x)) =
        fun x => u x * y x + z 0 x := by
      funext x
      rw [evaluate_succ]
      rfl
    rw [he,Nat.succ_mul]
    exact hh

/-- A uniform bound, including the empty coefficient block. -/
def oddCost (m k : ℕ) := 1 + (k*m+m) * (15*m+7)

theorem synthesis_oddEvaluate (hb : IsPower b) (y : BitString n → K)
    (hy : wires b y ⊆ s) (z : Fin k → BitString n → K) (hz : ∀ i, wires b (z i) ⊆ s) :
    Synthesis interpretation s (wires b (fun x => oddEvaluate (fun j => z j x) (y x)))
      (oddCost m k) := by
  cases k with
  | zero =>
    apply (Synthesis.const (s := s) false).mono .rfl _ (by unfold oddCost; omega)
    rintro _ ⟨i,rfl⟩
    simp [oddEvaluate]
  | succ k =>
    let v (x : BitString n) := y x ^ 2
    let u (x : BitString n) := evaluate (fun j => z j x) (v x)
    have hs : Synthesis interpretation s (wires b v) (productCost m) := by
      simpa only [v,sq] using synthesis_product b hb hy hy
    have hu : Synthesis interpretation (s ∪ wires b v) (wires b u)
        (k * (productCost m + 4*m)) :=
      synthesis_power_evaluate b hb v Set.subset_union_right z
        (fun j => (hz j).trans Set.subset_union_left)
    have hh := (hs.trans hu).trans (synthesis_product b hb (u := u)
      Set.subset_union_right (hy.trans Set.subset_union_left))
    simp only [oddEvaluate_eq]
    apply hh.mono .rfl .rfl
    unfold oddCost productCost
    nlinarith [Nat.zero_le m]

theorem complexity_oddBit (hb : IsPower b) (r : Fin m) (k : ℕ) :
    complexity interpretation (single (oddBit b r k)) ≤ oddCost m k := by
  let y (x : BitString (k*m+m)) := encode b (argumentWord k m x)
  let z (j : Fin k) (x : BitString (k*m+m)) := coefficients b k x j
  have hy : wires b y ⊆ inputs (k*m+m) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.natAdd (k*m) i,funext fun x => (coord_encode b i (argumentWord k m x)).symm⟩
  have hz (j : Fin k) : wires b (z j) ⊆ inputs (k*m+m) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨Fin.castAdd m (finProdFinEquiv (j,i)),
      funext fun x => (coord_encode b i (coefficientWords k m x j)).symm⟩
  exact ((synthesis_oddEvaluate b hb y hy z hz).mono .rfl
    (Set.singleton_subset_iff.mpr ⟨r,rfl⟩) le_rfl).complexity_le

theorem complexity_le_oddMasked_add_one (r : Fin m) (k : ℕ) (f : BooleanFunction m) :
    complexity interpretation (single f) ≤
      complexity interpretation (single (oddMasked b r k f)) + 1 := by
  simpa using complexity_zero_prefix (m := m) (k*m) (oddMasked b r k f)

end QGCT.Masking
