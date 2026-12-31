module

public import QGCT.Spectral.Rank
public import QGCT.GeometricComplexity.EquationDegree
public import QGCT.TensorPricing.Bond

/-!
# The same number controls compression, price and orbit separation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Finset
open scoped Classical

namespace QGCT.Spectral


open QGCT.GeometricComplexity.Orbit QGCT.TensorPricing

def capacity (a : ℕ → ℝ) (M d : ℕ) := min d (visible a M).card

structure Sharp {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) : Prop where
  rank : T.rank = r
  leading : ∀ j, j ≤ r → ∃ f : Fin j → Fin d, (T.submatrix f f).det ≠ 0

variable {a : ℕ → ℝ} {M d r : ℕ} {T : Matrix (Fin d) (Fin d) ℂ}

theorem Data.sharp (h : Data mass a) (M d : ℕ) :
    Sharp (table a M d) (capacity a M d) := by
  refine ⟨h.rank_eq M d,fun j hj => ?_⟩
  obtain ⟨hd,hc⟩ := le_min_iff.mp hj
  exact ⟨Fin.castLE hd,by rw [leading]; exact h.visible_det hc⟩

theorem Sharp.carries (h : Sharp T r) (b : ℕ) : Carries T b ↔ r ≤ b := by
  rw [← h.rank]
  refine ⟨Carries.lower,fun hb => ?_⟩
  obtain ⟨U,V,he⟩ := carries_rank T
  let f := Fin.castLE hb
  let A := Matrix.of fun i (j : Fin b) => if hj : j.val < T.rank then U i ⟨j,hj⟩ else 0
  let B := Matrix.of fun (i : Fin b) j => if hi : i.val < T.rank then V ⟨i,hi⟩ j else 0
  refine ⟨A,B,he.trans ?_⟩
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  refine Fintype.sum_of_injective f (Fin.castLE_injective _) _ _ ?_ ?_
  · intro k hk
    have hn : ¬k.val < T.rank := fun h' => hk ⟨⟨_,h'⟩,rfl⟩
    simp [A,hn]
  intro k
  simp [A,B,f]

theorem Sharp.price {E : Type*} [PseudoMetricSpace E] (h : Sharp T r) (hr : 0 < r)
    (x y : E) :
    IsLeast {p | ∃ b, Carries T b ∧ p = dist x y * bits b} (dist x y * bits r) := by
  rw [← h.rank] at hr ⊢
  exact optimal_twoSitePrice x y T hr

variable {S : Set (Matrix (Fin d) (Fin d) ℂ)}

theorem Sharp.outside (h : Sharp T r) :
    T ∉ hull S ↔ ∀ B ∈ S, B.rank < r := by
  constructor
  · intro hn B hb
    by_contra! he
    exact hn (mem_hull_of_rank hb (h.rank.le.trans he))
  intro hb he
  obtain ⟨f,hf⟩ := h.leading r le_rfl
  exact hf ((at_minor f f T).symm.trans (he _ fun B hB => minor_vanishes f f (hb B hB)))

theorem Sharp.equation (h : Sharp T r) {B} (hb : B ∈ S) (hm : ∀ A ∈ S, A.rank ≤ B.rank)
    (hg : B.rank < r) :
    IsLeast {d | ∃ p, Separates S T p ∧ p.totalDegree = d} (B.rank+1) := by
  have hd (p) (hp : Separates S T p) : B.rank < p.totalDegree :=
    (hp.1 B hb).degree (fun he => hp.2 (by rw [he,map_zero]))
  constructor
  · obtain ⟨f,hf⟩ := h.leading (B.rank+1) hg
    have he : Separates S T (minor f f) :=
      ⟨fun A hA => minor_vanishes f f (Nat.lt_succ_of_le (hm A hA)),by rw [at_minor]; exact hf⟩
    exact ⟨_,he,le_antisymm (minor_degree _ _) (hd _ he)⟩
  rintro _ ⟨p,hp,rfl⟩
  exact hd _ hp

end QGCT.Spectral
