module

public import QGCT.TensorPricing.TriangleCost
public import Mathlib.Data.Fin.VecNotation

/-!
# The first strictly cheaper triangle

At level six, take the six permutations of three labels. Retaining
only unequal pairs at each vertex implements the diagonal tensor
over every field. Near-saturation then excludes any cheaper triple
of dimensions on three sites at equal distance.
-/

@[expose] public section
noncomputable section
open Matrix Finset

namespace QGCT.TensorPricing.Triangle

variable {K : Type*} [Field K] {p s q : ℕ}

def IsMatching {r : ℕ} (x : Fin r → Fin p) (y : Fin r → Fin s) (z : Fin r → Fin q) : Prop :=
  ∀ i j k, x i = x j → y i = y k → z j = z k → i = j ∧ i = k

/-- A diagonal restriction by selectors. -/
theorem supports_matching (K : Type*) [Field K] {r : ℕ}
    (x : Fin r → Fin p) (y : Fin r → Fin s) (z : Fin r → Fin q)
    (h : IsMatching x y z) : Supports K p s q r := by
  let A : Matrix (Fin r) (Fin p × Fin s) K := Matrix.of fun i a =>
    if a = (x i, y i) then 1 else 0
  let B : Matrix (Fin r) (Fin p × Fin q) K := Matrix.of fun j a =>
    if a.2 = z j then if a.1 = x j then 1 else 0 else 0
  let C : Matrix (Fin r) (Fin s × Fin q) K := Matrix.of fun k a =>
    if a.2 = z k then if a.1 = y k then 1 else 0 else 0
  refine ⟨A,B,C,?_⟩
  intro i j k
  have hv : (A *ᵥ block B C j k) i = block B C j k (x i, y i) := by
    simp [A, Matrix.mulVec, dotProduct, ite_mul]
  rw [hv]
  unfold block
  rw [Finset.sum_eq_single (z j)]
  · by_cases hi : i = j ∧ i = k
    · obtain ⟨rfl,rfl⟩ := hi
      simp [B,C]
    rw [ite_eq_right hi]
    by_cases hx : x i = x j
    · by_cases hy : y i = y k
      · have hz : z j ≠ z k := fun he => hi (h i j k hx hy he)
        simp [B,C,hz]
      simp [B,C,hy]
    simp [B,hx]
  · intro t _ ht; simp [B, ht]
  · simp

def red : Fin 6 → Fin 3 := ![0,0,1,1,2,2]
def green : Fin 6 → Fin 3 := ![1,2,0,2,0,1]
def blue : Fin 6 → Fin 3 := ![2,1,2,0,1,0]

theorem six_matching : IsMatching red green blue := by
  unfold IsMatching
  decide

theorem supports_six (K : Type*) [Field K] : Supports K 3 3 3 6 :=
  supports_matching K _ _ _ six_matching

theorem Supports.edge_lower (h : Supports K p s q 6) (hv : p*s*q < 6^2) :
    2 ≤ p ∧ 2 ≤ s ∧ 2 ≤ q := by
  obtain ⟨hps,hpq,hsq⟩ := h.all_gaps hv
  obtain ⟨hp,hs,hq⟩ := h.all_ceilings (by decide) hv
  have low (a b : ℕ) (hb : b+2 ≤ 6) (hab : 6+2 ≤ a*b) : 2 ≤ a := by
    by_contra! hh
    have := Nat.mul_le_mul_right b (show a ≤ 1 by omega)
    omega
  exact ⟨low p s hs hps, low s q hq hsq, low q p hp (by rwa [mul_comm])⟩

theorem Supports.volume_six (h : Supports K p s q 6) :
    27 ≤ p*s*q := by
  by_cases hv : p*s*q < 6^2
  · obtain ⟨hps,hpq,hsq⟩ := h.all_gaps hv
    obtain ⟨hp,hs,hq⟩ := h.edge_lower hv
    rcases hp.eq_or_lt with he|hp
    · subst p; exact le_trans (by decide : 27 ≤ 8*4) (Nat.mul_le_mul hps (by omega))
    rcases hs.eq_or_lt with he|hs
    · subst s; exact le_trans (by decide : 27 ≤ 8*4) (Nat.mul_le_mul hps (by omega))
    rcases hq.eq_or_lt with he|hq
    · subst q; rw [mul_right_comm]; exact le_trans (by decide : 27 ≤ 8*4)
        (Nat.mul_le_mul hpq (by omega))
    exact Nat.mul_le_mul (Nat.mul_le_mul hp hs) hq
  omega

theorem minUnitCost_six (K : Type*) [Field K] :
    minUnitCost K 6 = 3 * Real.log 3 := by
  have h := minUnitCost_isLeast K (by decide : 0 < 6)
  refine le_antisymm ?_ ?_
  · have hu := h.2 (show unitCost 3 3 3 ∈ unitCosts K 6 from ⟨_,_,_,supports_six K,rfl⟩)
    unfold unitCost at hu
    push_cast at hu
    linarith only [hu]
  obtain ⟨p,s,q,he,hv⟩ := h.1
  rw [← hv, he.unitCost_eq_log (by decide)]
  have hl := Real.log_le_log (by norm_num : 0 < (3:ℝ)^3)
    (show (3:ℝ)^3 ≤ (↑(p*s*q) : ℝ) from by exact_mod_cast he.volume_six)
  simpa only [Real.log_pow,Nat.cast_ofNat] using hl

end QGCT.TensorPricing.Triangle
