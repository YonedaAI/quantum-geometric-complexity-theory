module

public import QGCT.Marked.Gram

/-!
# Sharp return time and dimension at that time
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset QGCT.Periodic

namespace QGCT.Marked


open QGCT.Spectral

variable {W : Type*} [Fintype W] [DecidableEq W]
  {U : Matrix W W ℂ} {v : W → ℂ} {L : ℕ} {p a : ℕ → ℝ}

theorem supported (hp : HasSum p 1) (h : Data p a) : ∃ i, 0 < p i := by
  by_contra! hz
  have he : p = 0 := funext fun i => le_antisymm (hz i) (h.pos i)
  have h' := hp.tsum_eq
  simp [he] at h'

theorem Matches.dimension (hv : Matches U v (moment p a) L) (h : Data p a)
    (ha : ∀ i, a i < 1) (hp : HasSum p 1) (hL : 0 < L) :
    L + 1 ≤ Fintype.card W := by
  have hm := realizes h ha hp hL
  have hr := ranks (m := L+1) (v := v) (w := state p a L) hv.unitary hm.unitary
    (fun i hi => (hv.observe i (by omega)).trans (hm.observe i (by omega)).symm)
  rw [independent h ha (supported hp h) hL (by omega)] at hr
  exact hr.symm.trans_le (rank_le_card_height _)

theorem Matches.sharp (hv : Matches U v (moment p a) L) (h : Data p a)
    (ha : ∀ i, a i < 1) (hp : HasSum p 1) (hL : 0 < L) (hu : U ^ (2*L) = 1) :
    2*L ≤ Fintype.card W := by
  have hm := realizes h ha hp hL
  have hr := ranks (m := 2*L) (v := v) (w := state p a L) hv.unitary hm.unitary
    (fun i hi => (hv.fold hu hi.le).trans (hm.fold (returns (by omega)) hi.le).symm)
  rw [independent h ha (supported hp h) hL le_rfl] at hr
  exact hr.symm.trans_le (rank_le_card_height _)

theorem optimum (h : Data p a) (ha : ∀ i, a i < 1) (hp : HasSum p 1) (hL : 0 < L)
    (hs : ∃ i, 0 < p i ∧ 0 < a i) :
    Matches (clock (2*L)) (state p a L) (moment p a) L ∧
    orderOf (clock (2*L)) = 2*L ∧ Fintype.card (Modes (2*L)) = 2*L ∧
    ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (V : Matrix Y Y ℂ) (w : Y → ℂ) (n : ℕ),
      Matches V w (moment p a) L → 0 < n → V ^ n = 1 →
        2*L ≤ n ∧ L+1 ≤ Fintype.card Y ∧ (n = 2*L → 2*L ≤ Fintype.card Y) := by
  have hm := realizes h ha hp hL
  have hh := decreases h ha hs
  have hr := returns (by omega : 0 < 2*L)
  have hd := orderOf_dvd_of_pow_eq_one hr
  have hn := Nat.pos_of_dvd_of_pos hd (by omega)
  refine ⟨hm,le_antisymm (Nat.le_of_dvd (by omega) hd)
    (hm.order hh hn (pow_orderOf_eq_one _)), size (by omega),?_⟩
  intro Y _ _ V w n hw hn' hv
  exact ⟨hw.order hh hn' hv,hw.dimension h ha hp hL,
    fun he => hw.sharp h ha hp hL (he ▸ hv)⟩

end QGCT.Marked
