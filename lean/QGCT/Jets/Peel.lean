module

public import QGCT.Jets.Atoms
public import QGCT.Jets.Variation
public import QGCT.Jets.Isolation

/-!
# One spectral atom computes one directional derivative

The direction is the vector carried by the new frequency. The
identity holds termwise, including for repeated derivative orders.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology Classical

namespace QGCT.Jets

variable {p g : ℕ → ℝ} {A : Axis} {w : List ℕ} {s : ℝ} {k d : ℕ}

theorem Once.remainder (h : Once A.freq (d+1) (s+A.freq k) k) {j : ℕ} (hj : j ≠ k) :
    Once A.freq d (s-A.freq j+A.freq k) k := by
  intro l hl he
  have hh := h (j::l) (by simp [hl]) (by rw [total_cons,he]; ring)
  simpa [List.count_cons,hj] using hh

theorem Once.no_double (h : Once A.freq (d+1) (s+A.freq k) k) {e : ℕ} (he : e+1 = d) :
    ¬Rep A.freq e (s-A.freq k) := by
  rintro ⟨l,hl,hs⟩
  have hh := h (k::k::l) (by simp [hl,he]) (by rw [total_cons,total_cons,hs]; ring)
  simp only [List.count_cons_self] at hh
  omega

theorem Law.peel_word (h : Law p g) (hs : Once A.freq w.length (s+A.freq k) k) :
    atom p g A w (s+A.freq k) = p k * weightAt p g A (variation (A.direction g k) w) s := by
  induction w generalizing s with
  | nil =>
    have hn : ¬Rep A.freq (0:ℕ) (s+A.freq k) := by
      rintro ⟨l,hl,he⟩
      have hh := hs l hl he
      simp [List.length_eq_zero_iff.mp hl] at hh
    rw [atom_missing p hn]
    simp [weightAt]
  | cons r w ih =>
    let P := variation (A.direction g k) w
    let a := A.factor p g r k * atom p g A w s
    have h₁ := hasSum_ite_eq k a
    have h₂ := (h.pref_sum A r P s).mul_left (p k)
    have ht : HasSum (fun j => A.factor p g r j * atom p g A w (s+A.freq k-A.freq j))
        (a + p k * weightAt p g A (pref r P) s) := by
      refine (h₁.add h₂).congr_fun fun j => ?_
      by_cases hj : j = k
      · subst j
        have hz : weightAt p g A P (s-A.freq k) = 0 :=
          weight_missing p fun e he =>
            hs.no_double (variation_degree _ w e he)
        simp [hz,a]
      rw [ite_eq_right hj,zero_add,show s+A.freq k-A.freq j = s-A.freq j+A.freq k by ring,
        ih (hs.remainder hj)]
      unfold P
      ring
    rw [(h.atom_sum A r w (s+A.freq k)).unique ht,variation_cons,weightAt,weightAt,reduce_cons]
    unfold a Axis.factor P
    ring

theorem Law.peel_poly (h : Law p g) {P : Expr} (hd : pureDeg d P)
    (hs : Once A.freq d (s+A.freq k) k) :
    weightAt p g A P (s+A.freq k) = p k * weightAt p g A (derive (A.direction g k) P) s := by
  rw [weightAt,weightAt,reduce_derive,← reduce_mul]
  apply reduce_congr
  intro e he
  apply h.peel_word
  rwa [hd e he]

end QGCT.Jets
