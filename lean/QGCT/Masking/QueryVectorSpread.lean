module

public import QGCT.Masking.QueryVectorConstant

/-!
# A common support of q rows realizes min(w, 2^q) distinct output coordinates
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

variable {A W : ℕ → ℕ} {u a : ℝ}

theorem compare_blank (F : BitString n → BitString j) (hy : 0≤y)
    (he : x*(edits F (blank n j):ℝ)/2^n≤ε) (hδ : y*(edits F (blank n j):ℝ)/2^n≤δ) :
    Comparison 0 x ε y δ F (blank n j) := by
  have ha {z : ℝ} (hz : z≤x) : z*edits F (blank n j)/2^n ≤ ε := by
    apply le_trans _ he
    gcongr
  have hb {z : ℝ} (hz : z≤y) : z*edits F (blank n j)/2^n ≤ δ := by
    apply le_trans _ hδ
    gcongr
  refine ⟨?_,fun _ _ d R _ hs _ ht => (R.power_bound _ _ ht d).trans (ha hs),
    fun _ _ _ R P hs => (tv_bound R P _ _).trans (ha hs),
    fun _ _ _ R _ _ hE hs => (effect_bound R _ _ hE).trans (ha hs),
    fun _ _ _ _ R P hl hs => (constant_tv R F P hl).trans (hb hs),
    fun _ _ _ R E hs => (constant_effect R F E).trans (hb (by linarith only [hy,hs]))⟩
  intro d hd _
  exact ⟨Equiv.refl _,fun _ i => False.elim (Nat.not_lt_zero _ (i.isLt.trans_le hd))⟩

theorem spread (n w : ℕ) (hq : d ≤ 2^n) :
    ∃ F : BitString n → BitString w, edits F (blank n w) ≤ d ∧
      min w (2^d) ≤ (coordinates F).ncard := by
  let D := min w (2^d)
  let e : Fin d ↪ BitString n :=
    (Fin.castLEEmb (by simpa [BitString] using hq)).trans (Fintype.equivFin _).symm.toEmbedding
  let z : Fin D ↪ (Fin d → Bool) :=
    (Fin.castLEEmb (by simp [D])).trans
      (Fintype.equivFin _).symm.toEmbedding
  let h : Fin D ↪ Fin w := Fin.castLEEmb (min_le_left ..)
  let M (i : Fin d) := Function.extend h (fun j => z j i) (origin w)
  let F := Function.extend e M (blank n w)
  have hf (i : Fin d) (j : Fin D) : F (e i) (h j) = z j i := by
    rw [show F (e i) = M i from e.injective.extend_apply ..]
    exact h.injective.extend_apply ..
  refine ⟨F,?_,?_⟩
  · apply le_trans _ (show #(univ.image e) ≤ d from card_image_le.trans (by simp))
    apply card_le_card
    intro i hi
    by_contra hn
    exact (mem_filter.mp hi).2 (Function.extend_apply' M (blank n w) i
      (fun ⟨u,hu⟩ => hn (mem_image.mpr ⟨u,mem_univ _,hu⟩)))
  let W : Fin D → BooleanFunction n := fun i => wire F (h i)
  have hw : Function.Injective W := by
    intro i j he
    apply z.injective
    funext x
    exact (hf x i).symm.trans ((congrFun he (e x)).trans (hf x j))
  apply le_trans _ (Set.ncard_mono (show Set.range W ⊆ coordinates F by
    rintro _ ⟨i,rfl⟩
    exact ⟨h i,rfl⟩))
  rw [Set.ncard_range_of_injective hw]
  simp [D]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
