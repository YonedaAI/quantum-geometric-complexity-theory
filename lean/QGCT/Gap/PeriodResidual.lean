module

public import QGCT.Gap.PeriodNear

/-!
# Removing an optimal component keeps the total gap fixed

At a fractional boundary one further coordinate of the
joint slack and weight vector vanishes. The remaining
unnormalized coordinates do not increase.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Submodule

variable {A : ι → κ → ℝ} {d : ι → ℝ} {x : κ → ℝ}

variable {y : ι → ℝ}

variable {B m N : ℕ}

variable {z : κ → ℝ} {w : ι → ℝ} {T t : ℝ}

def residual {α : Type} (T t : ℝ) (x z : α → ℝ) :=
  (T-t)⁻¹ • (T • x - t • z)

omit [Fintype ι] in
theorem residual_profile (A : ι → κ → ℝ) (d : ι → ℝ) (x z : κ → ℝ) (y w : ι → ℝ)
    (ht : t < T) (i) :
    (T-t)*profile A d (residual T t x z) (residual T t y w) i =
      T*profile A d x y i - t*profile A d z w i := by
  have hp := (sub_pos.mpr ht).ne'
  rcases i with i|i
  · simp only [profile,Sum.elim_inl,slack,residual,dotProduct_smul,dotProduct_sub,smul_eq_mul]
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hp]
    ring
  simp only [profile,Sum.elim_inr,residual,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ hp,one_mul]

theorem Pairing.residual_gap (h : Pairing A d 1 z w) (x : κ → ℝ) (y : ι → ℝ)
    (ht : t < T) :
    (T-t)*gap d (residual T t x z) (residual T t y w) = T*gap d x y := by
  have hp := (sub_pos.mpr ht).ne'
  simp only [gap,residual,dotProduct_smul,dotProduct_sub,smul_dotProduct,sub_dotProduct,smul_eq_mul]
  rw [mul_sub,← mul_assoc,mul_inv_cancel₀ hp,← mul_assoc,mul_inv_cancel₀ hp,h.equal]
  ring

theorem Contest.subtract (h : Contest A d x y) (g : Pairing A d 1 z w) (ht : t < T)
    (hs : ∀ i, 0 ≤ T*profile A d x y i - t*profile A d z w i) :
    Contest A d (residual T t x z) (residual T t y w) := by
  have hp := sub_pos.mpr ht
  have hq (i) : 0 ≤ profile A d (residual T t x z) (residual T t y w) i :=
    nonneg_of_mul_nonneg_right ((residual_profile A d x z y w ht i).symm ▸ hs i) hp
  refine ⟨fun i => hq (.inl i),fun i => hq (.inr i),?_⟩
  have hy := h.total
  have hw := g.total
  unfold mix at hy hw ⊢
  simp only [residual,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_smul,sub_smul,
    ← Finset.smul_sum,sum_sub_distrib,hy,hw]
  rw [← sub_smul,inv_smul_smul₀ hp.ne']

theorem consume (h : Contest A d x y) (g : Pairing A d 1 z w)
    (ht : 0 < T) (hm : (m:ℝ) < T)
    (hz : ∀ i, profile A d x y i = 0 → profile A d z w i = 0)
    (hn : ¬ ∀ i, m*profile A d z w i ≤ T*profile A d x y i) :
    ∃ t : ℝ, 0 < t ∧ t < m ∧ ∃ u v, Contest A d u v ∧
      (T-t)*gap d u v = T*gap d x y ∧
      (∀ i, (T-t)*profile A d u v i ≤ T*profile A d x y i) ∧
      live (profile A d u v) ⊂ live (profile A d x y) := by
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  have hw : Contest A d z w := ⟨g.feasible,g.pos,g.total⟩
  have hp (i) := mul_nonneg ht.le (h.nonneg i)
  have h₀ (i) (hi : T*profile A d x y i = 0) :=
    hz i ((mul_eq_zero.mp hi).resolve_left ht.ne')
  have hg : 0 < profile A d z w j :=
    pos_of_mul_pos_right ((hp j).trans_lt hj) (Nat.cast_nonneg _)
  obtain ⟨t,ht',he,i,hi,hy⟩ := boundary _ _ hp h₀ ⟨j,hg⟩
  have hl : t < m := lt_of_not_ge fun h' => hj.not_ge
    ((mul_le_mul_of_nonneg_right h' hg.le).trans (sub_nonneg.mp (he j)))
  have hT := hl.trans hm
  refine ⟨t,ht',hl,_,_,h.subtract g hT he,g.residual_gap _ _ hT,?_,?_,?_⟩
  · intro i
    rw [residual_profile _ _ _ _ _ _ hT]
    exact sub_le_self _ (mul_nonneg ht'.le (hw.nonneg i))
  · intro i hs
    rw [mem_live] at hs ⊢
    intro hu
    have hv := residual_profile A d x z y w hT i
    rw [hu,hz i hu,mul_zero,mul_zero,sub_self] at hv
    exact hs ((mul_eq_zero.mp hv).resolve_left (sub_pos.mpr hT).ne')
  intro hs
  have hv := residual_profile A d x z y w hT i
  rw [hy] at hv
  have hu := (mul_eq_zero.mp hv).resolve_left (sub_pos.mpr hT).ne'
  exact ((mem_live i).mp (hs ((mem_live i).mpr (ne_of_apply_ne (T*·)
    (by simpa using hi.ne'))))) hu

end QGCT.Gap.Cover.Determinants
