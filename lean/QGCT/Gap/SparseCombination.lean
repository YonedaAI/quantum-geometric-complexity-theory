module

public import QGCT.Gap.SparseSound

/-!
# Combining a guard and any real score before rounding

One domain can serve many simultaneous lower bounds. The only
requirement on its guard is a sufficiently high value on every
pool whose paid part was omitted.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Sparse

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Round (budget level)
open Balance (paid Tables mem_paid)
open Zone (Label)

variable {D : Set (Pool n)} {w : D → Label b k}

open LinearRank (Rank GateBound)

variable {p q : Rank (BooleanFunction n)}

def blend (q p : Rank (BooleanFunction n)) (k : ℕ) : Rank (BooleanFunction n) where
  value S := (q.value S + k*p.value S)/(k+1)
  empty := by simp [p.empty,q.empty]
  mono := fun _ _ he => div_le_div_of_nonneg_right
    (add_le_add (q.mono he) (mul_le_mul_of_nonneg_left (p.mono he) (Nat.cast_nonneg _)))
    (by positivity)
  square S T := by
    rw [← add_div,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [q.square S T,
      mul_le_mul_of_nonneg_left (p.square S T) (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

theorem blend_free (hq : q.value (inputs n) = 0) (hp : p.value (inputs n) = 0) (k : ℕ) :
    (blend q p k).value (inputs n) = 0 := by simp [blend,hq,hp]

theorem blend_gate (gq : GateBound q 1) (gp : GateBound p 1) (k : ℕ) :
    GateBound (blend q p k) 1 := by
  refine ⟨zero_le_one,fun S o v hv => ?_⟩
  simp only [blend]
  rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [gq.step S o v hv,
    mul_le_mul_of_nonneg_left (gp.step S o v hv) (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

structure Protects (D : Set (Pool n)) (q : Rank (BooleanFunction n)) (s : ℕ) : Prop where
  free : q.value (inputs n) = 0
  gate : GateBound q 1
  high : ∀ S, erase S ∉ D → (s:ℝ) ≤ q.value S

theorem blend_high (h : Protects D q ((k+1)*b)) (p : Rank (BooleanFunction n)) (he : erase S ∉ D) :
    (b:ℝ) ≤ (blend q p k).value S := by
  change (b:ℝ) ≤ (q.value S + k*p.value S)/(k+1)
  rw [le_div_iff₀ (by positivity),mul_comm]
  have hj := h.high S he
  push_cast at hj
  exact hj.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (p.nonneg _)))

theorem ratio (q : Rank (BooleanFunction n)) (k : ℕ) (ht : (b:ℝ) ≤ p.value T) :
    (k:ℝ)/(k+1) * b ≤ min (b:ℝ) ((blend q p k).value T) := by
  refine le_min (mul_le_of_le_one_left (Nat.cast_nonneg _)
    ((div_le_one (by positivity)).mpr (by linarith))) ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left (q.nonneg _))

theorem Protects.compile (h : Protects D q ((k+1)*b))
    (gp : GateBound p 1) (hp : p.value (inputs n) = 0) :
    ∃ w : D → Label b k, Valid w ∧ ∀ T, (b:ℝ) ≤ p.value T → Reaches w T := by
  let g := blend_gate h.gate gp k
  let z := blend_free h.free hp k
  let P := Round.rounded g z b k
  obtain ⟨w,hw,he⟩ := encode (D:=D) P (Round.bounded _ _ _ _)
    (fun S hs => Round.full g z k (blend_high h p hs))
  refine ⟨w,hw,fun T ht => ?_⟩
  have hm := (mul_le_mul_of_nonneg_left (ratio q k ht)
    (Nat.cast_nonneg (Round.scale b k) : (0:ℝ) ≤ _)).trans (Round.retain g z b k T)
  change (Round.scale b k:ℝ) * (k / (k+1) * b) ≤ P.value T at hm
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)] at hm
  have hh : Round.scale b k * (k*b) ≤ P.value T * (k+1) := by exact_mod_cast hm
  rw [Reaches,he,Round.level_eq]
  linarith only [hh]

theorem Protects.complete (h : Protects D q ((k+1)*b)) (ht : (b:ℝ) ≤ maximumPrice T) :
    ∃ w : D → Label b k, Valid w ∧ Reaches w T := by
  obtain ⟨p,hp,gp,he⟩ := (greatest_real_score T).1
  obtain ⟨w,hw,hu⟩ := h.compile gp hp
  exact ⟨w,hw,hu _ (ht.trans_eq he.symm)⟩

end QGCT.Gap.Library.Sparse
