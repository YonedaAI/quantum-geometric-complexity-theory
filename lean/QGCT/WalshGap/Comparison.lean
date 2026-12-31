module
public import QGCT.WalshGap.Quantitative
public import QGCT.WalshComplex.Model

/-!
# Comparison of the two attained minima, including a price interval above saturation
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace QGCT.WalshGap
open QGCT.Walsh

theorem advantage {d k : ℕ} {B : ℝ} (hd : Odd d) (hl : 3 ≤ d)
    (he : k = 1 ∨ k+1 = 2^d) (hk : 0 < k) (hb : 0 < B)
    (hs : B^2 < (k:ℝ)^2 / (2:ℝ)^d + 1 / ((2:ℝ)^d)^3) :
    let t := min (B * Real.sqrt ((2:ℝ)^d) / k) 1
    ∃ u v, IsLeast (WalshComplex.errors d k B) u ∧ IsLeast (possible d k B) v ∧
      penalty ((2:ℝ)^d) k B t ≤ v-u ∧ u < v := by
  intro t
  have hn : 1 ≤ 2^d := Nat.one_le_pow _ _ (by decide)
  have hc := WalshComplex.minimum (show k ≤ 2^d by omega) hk hb.le
  obtain ⟨v,hv⟩ := Frames.attained d k hb.le
  obtain ⟨A,hr,hp,ha⟩ := hv.1
  refine ⟨_,v,hc,hv,?_,?_⟩
  · rw [← ha]
    exact quantitative hd hl he hk hb.le hr hp rfl
  · rw [← ha]
    exact sub_pos.mp (strict hd hl he hk hb hr hp rfl hs)

end QGCT.WalshGap
