module

public import QGCT.Jets.Isolation

/-!
# Separating the exponent of a spectral mode from its label

The label gives the direction of interpolation. Exponents determine
which words may contribute at a given observation frequency.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

def curve (x : ℝ) (r : ℕ) := x^r

def ordinary (g : ℕ → ℝ) (k : ℕ) := curve (g k)

theorem ordinary_unit {g : ℕ → ℝ} (h : Ladder g) (k r : ℕ) : |ordinary g k r| ≤ 1 := by
  rw [ordinary,curve,abs_of_nonneg (pow_nonneg (h.lo _) r)]
  exact pow_le_one₀ (h.lo _) (h.hi _).le

structure Axis where
  direction : (ℕ → ℝ) → ℕ → ℕ → ℝ := ordinary
  unit : ∀ {g}, Ladder g → ∀ k r, |direction g k r| ≤ 1
  freq : ℕ → ℝ
  ok : ℕ → ℝ → Prop
  lo : ∀ j, 0 ≤ freq j
  base : ok 0 0
  pos : ∀ {d t}, ok (d+1) t → 0 ≤ t
  lower : ∀ {d t}, ok d t → ∀ {j}, j < d → ¬Rep freq j t
  extend : ∀ {d t}, ok d t → ∀ᶠ k in atTop,
    ok (d+1) (t+freq k) ∧ Once freq (d+1) (t+freq k) k

def Ladder.axis {g : ℕ → ℝ} (h : Ladder g) : Axis where
  unit := ordinary_unit
  freq := g
  ok := Good g
  lo := h.lo
  base := good_zero g
  pos := by
    intro d t ht
    have hh := ht.2
    push_cast at hh
    linarith
  lower := by
    rintro d t ht j hj ⟨l,hl,rfl⟩
    have hd : (l.length:ℝ)+1 ≤ d := by exact_mod_cast (show l.length+1 ≤ d by omega)
    linarith [ht.2,h.bound l]
  extend := h.approach.extend

end QGCT.Jets
