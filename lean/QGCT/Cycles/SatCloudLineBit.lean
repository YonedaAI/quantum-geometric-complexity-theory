module

public import QGCT.Cycles.SatCloudCutRate
public import QGCT.Cycles.LinePrice
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Every injective scalar encoding pays the same leading cut price

This treats Boolean indicators, their complements, and arbitrary distinct
field values on equal footing. The rank loss under changing the two
scalars is at most one.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Cut
open QGCT.Catalog.Split (Name number number_inj number_length reject accept)
variable {x y P : Word} {a s j L M : ℕ} {c : Bool}

open Line
variable {K : Type*} [Field K] {φ : Bool → K}

theorem scalar_rank (hφ : Function.Injective φ) (f : Word → Bool) (n k : ℕ) (c : Bool) :
    (reject K (truth f c) n k).rank ≤ (slice (φ ∘ f) k (n-k)).rank + 1 := by
  let J : Matrix (Config k) (Config (n-k)) K :=
    vecMulVec (fun _ => φ (!c)) (fun _ => 1)
  have hd : φ c - φ (!c) ≠ 0 :=
    sub_ne_zero.mpr (hφ.ne (by cases c <;> decide))
  have he : reject K (truth f c) n k =
      (φ c-φ (!c))⁻¹ • (slice (φ ∘ f) k (n-k) - J) := by
    ext x y
    simp only [reject,Matrix.of_apply,truth,Set.mem_ofPred_eq,Matrix.smul_apply,
      Matrix.sub_apply,slice,J,vecMulVec_apply,mul_one,smul_eq_mul,Function.comp_apply]
    by_cases h : f (List.ofFn x ++ List.ofFn y) = c
    · simp [h,hd]
    have ht : f (List.ofFn x ++ List.ofFn y) = !c := by
      generalize f (List.ofFn x ++ List.ofFn y) = b at *
      cases b <;> cases c <;> simp_all
    simp [ht]
  rw [he]
  exact (Matrix.rank_smul_le _ _).trans ((Matrix.rank_sub_le _ J).trans
    (Nat.add_le_add_left (Matrix.rank_vecMulVec_le _ _) _))

theorem scalar_lower (hφ : Function.Injective φ) (hf : Cap f n M) (hs : M < 2^r)
    (hn : low r ≤ depth n k) :
    (depth n k - (pinCost r+639))/8 - 1 ≤
      Nat.log 2 (slice (φ ∘ f) k (n-k)).rank := by
  let d := (depth n k - (pinCost r+639))/8
  have hd : r.size < d := by unfold d;unfold low at hn;omega
  have hk : r*(8*r.size+19)+8*d+639 ≤ k := by
    unfold d depth
    unfold low depth pinCost at *
    omega
  have hm : 8*d+639 ≤ n-k := by
    unfold d depth
    unfold low depth at hn
    omega
  have hh := (cap_rank K hf hs (Nat.size_le.mp le_rfl) hd hk hm).trans
    (scalar_rank hφ _ _ _ _)
  obtain ⟨u,hu⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  rw [hu,pow_succ] at hh
  apply Nat.le_log_of_pow_le (by decide)
  change 2^(d-1) ≤ _
  rw [hu,Nat.succ_sub_one]
  omega

variable {η : Rate}

theorem pay_log_le (hη : η.Calibrated) (a : ℕ) : (Nat.log 2 a : ℝ) ≤ η.pay a := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp [η.zero]
  exact (hη _).symm.le.trans (η.mono (Nat.pow_log_le_self 2 ha.ne'))

theorem pay_lower (hη : η.Calibrated) (hφ : Function.Injective φ) (hf : Cap f n M)
    (hs : M < 2^r) (k : ℕ) :
    (depth n k : ℝ) ≤ 8*η.pay (slice (φ ∘ f) k (n-k)).rank + low r := by
  have hh : depth n k ≤ 8*Nat.log 2 (slice (φ ∘ f) k (n-k)).rank + low r := by
    rcases le_total (low r) (depth n k) with hn|hn
    · have he := scalar_lower hφ hf hs hn
      unfold low
      omega
    omega
  exact (show (depth n k : ℝ) ≤ 8*(Nat.log 2 (slice (φ ∘ f) k (n-k)).rank : ℝ) +
    low r by exact_mod_cast hh).trans (by gcongr;exact pay_log_le hη _)

theorem pay_upper (hη : η.Calibrated) (φ : Bool → K) (hq : 1 ≤ q) (n k : ℕ) :
    8*(q:ℝ)*η.pay (slice (φ ∘ answer) k (n-k)).rank ≤
      ((q:ℝ)+4)*depth n k + fees q := by
  have hu : (slice (φ ∘ answer) k (n-k)).rank ≤ 2^Summary.bound q (depth n k) :=
    Summary.rank_bound (fun p => φ (decide p)) hq _ _
  refine (mul_le_mul_of_nonneg_left ((η.mono hu).trans_eq (hη _))
    (by positivity : 0 ≤ 8*(q:ℝ))).trans ?_
  exact_mod_cast bound_le q (depth n k)


end Cut

end Suffix

end CloudGeometry

end QGCT.Cycles
