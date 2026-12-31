module

public import QGCT.Invariants.Degree
public import QGCT.Marked.Dimension

/-!
# Joint classes of finite clocks

The shortest period forces a cyclic basis in the smallest dimension.
A half-period of real data classifies the entire pair.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Matrix Finset MvPolynomial

namespace QGCT.Invariants

open QGCT.Marked QGCT.Spectral

variable {W : Type*} [Fintype W] [DecidableEq W]
  {U V : Operator W} {v w : W → ℂ} {n L : ℕ} {p a m t : ℕ → ℝ}

def Together (A B C D : Operator W) :=
  ∃ G : GL W ℂ, change G A = C ∧ change G B = D

theorem undo (G H : GL W ℂ) (A : Operator W) :
    change (H⁻¹ * G) A = change H⁻¹ (change G A) := by
  simp only [change,_root_.mul_inv_rev,Units.val_mul,Matrix.mul_assoc]

theorem cancel (G : GL W ℂ) (A : Operator W) : change G⁻¹ (change G A) = A := by
  rw [← undo,inv_mul_cancel]
  simp [change]

theorem simultaneous [NeZero n] (hc : Fintype.card W = n)
    (hv : Cyclic U v n) (hw : Cyclic V w n) :
    Together U (reflection v) V (reflection w) ↔
      ∀ k, k < n → listValues U v k = listValues V w k := by
  constructor
  · rintro ⟨G,hG,hR⟩ k _
    have hh := invariant k G U (reflection v)
    rw [hG,hR,reads,reads] at hh
    exact hh.symm
  intro he
  let e := Fintype.equivFinOfCardEq hc
  obtain ⟨G,hG,hv'⟩ := model e hv
  obtain ⟨H,hH,hw'⟩ := model e hw
  have hr : reset e (listValues U v) = reset e (listValues V w) := by
    ext i j
    simp only [reset,of_apply,he _ (e j).isLt]
  refine ⟨H⁻¹ * G,?_,?_⟩
  · rw [undo,hG,← hH,cancel]
  rw [undo,hv',hr,← hw',cancel]

theorem full_cycle (h : Data p a) (ha : ∀ i, a i < 1) (hp : HasSum p 1)
    (hL : 0 < L) (hv : Matches U v (moment p a) L) (hu : U ^ (2*L) = 1) :
    Cyclic U v (2*L) := by
  have hm := realizes h ha hp hL
  refine ⟨hu,?_⟩
  rw [ranks hv.unitary hm.unitary (fun i hi => (hv.fold hu hi.le).trans
    (hm.fold (returns (by omega)) hi.le).symm)]
  exact independent h ha (supported hp h) hL le_rfl

theorem classes (hc : Fintype.card W = 2*L) (hL : 0 < L)
    (hv : Cyclic U v (2*L)) (hw : Cyclic V w (2*L))
    (hm : Matches U v m L) (ht : Matches V w t L) :
    Together U (reflection v) V (reflection w) ↔
      ∀ k, k ≤ L → m k = t k := by
  have : NeZero (2*L) := ⟨by omega⟩
  rw [simultaneous hc hv hw]
  constructor
  · intro he k hk
    apply Complex.ofReal_injective
    rw [← hm.observe k hk,← ht.observe k hk]
    exact he _ (by omega)
  intro he k hk
  rw [listValues,listValues,hm.fold hv.1 hk.le,ht.fold hw.1 hk.le,he _ (by omega)]

end QGCT.Invariants
