module

public import QGCT.Masking.QueryFusionUniform

/-!
# Uniform sparse comparisons through each coordinate-difference level
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}

open Magnitude (Resource)

variable {R : Resource} {N M T : ℕ → ℕ} {F G : Family N} {e : ℕ → ℝ}


variable {Q : ℕ → ℕ} {α a b : ℝ}

def Pulls (R : Resource) (M : ℕ → ℕ) (c : ℕ) (Q : ℕ → ℕ) (e : ℕ → ℝ) :=
  ∀ T, Scale T → ∀ F G : Family M,
    (∀ᶠ j in atTop, Data (F j) (G j) (c+1) (T j) (Q j) (e j)) → Small R G → Small R F

theorem frame_core (hm : LinearWidth M) (hw : Wide M)
    (he : ∀ᶠ j in atTop, 0 ≤ e j ∧ Sparsify.threshold (M j) c (Q j) (e j) ≤ a) :
    Pulls size M c Q e ∧ Pulls batchSize M c Q e := by
  obtain ⟨r,hr⟩ := exists_nat_gt (16*16384^2*|a| + 1)
  have hr' : 16*16384^2*a < (r:ℝ) := by linarith only [hr,le_abs_self a]
  have hp : 0 < r := by
    exact_mod_cast (show (0:ℝ) < r by linarith only [hr,abs_nonneg a])
  have hc (T : ℕ → ℕ) (hT : Scale T) (F G : Family M)
      (h : ∀ᶠ j in atTop, Data (F j) (G j) (c+1) (T j) (Q j) (e j)) :
      ∃ B, PolynomiallyBounded B ∧ ∀ᶠ j in atTop,
        size (F j) ≤ bill (M j) c (B j) (size (G j)) ∧
        batchSize (F j) ≤ bill (M j) c (B j) (batchSize (G j)) := by
    obtain ⟨B,hB,hb⟩ := hm.resolves (Sparsify.divide hT (show 0 < 2*r by positivity))
    refine ⟨B,hB,?_⟩
    filter_upwards [hb,h,he,hw.growth (show PolynomiallyBounded (fun _ => r) by fun_prop)
      (by norm_num : (1:ℝ)<2)] with j hj hh hu hr
    exact (hh.uniform hu.1 (by exact_mod_cast hr) (Nat.mul_div_le ..) hu.2 hr').bounds hj.1 hj.2
  constructor
  · intro T hT F G h hg
    obtain ⟨B,hB,hb⟩ := hc T hT F G h
    exact (bill_poly hm.poly hB hg c).mono (hb.mono fun _ hh => hh.1)
  intro T hT F G h hg
  obtain ⟨B,hB,hb⟩ := hc T hT F G h
  exact (bill_poly hm.poly hB hg c).mono (hb.mono fun _ hh => hh.2)

theorem Pulls.shared (hc : Pulls R M c Q e) (hR : Regular R)
    (hn : PolynomiallyBounded N) (hm : PolynomiallyBounded M) (hN : ∀ j, M j ≤ N j)
    (ht : Scale T) (hs : ∀ᶠ j in atTop, Shared (M j) r (F j) (G j))
    (h : ∀ᶠ j in atTop, Data (F j) (G j) (c+1) (T j) (Q j) (e j))
    (hg : Small R G) : Small R F := by
  induction r generalizing T F G with
  | zero =>
    have hC (j) : ∃ P : Chart (N j) (M j), Shared (M j) 0 (F j) (G j) →
        P.Fixed (F j) ∧ P.Fixed (G j) := by
      by_cases h : Shared (M j) 0 (F j) (G j)
      · obtain ⟨P,hP⟩ := h
        exact ⟨P,fun _ => hP⟩
      exact ⟨(chart_of_le (hN j)).some,fun hu => (h hu).elim⟩
    choose P hP using hC
    have hw := hs.mono (fun j hj => hP j hj)
    apply (hR.fixed hn hm P (hw.mono fun _ hh => hh.1)).mpr
    exact hc T ht _ _ ((h.and hw).mono fun _ hh => hh.1.descend hh.2.1 hh.2.2)
      ((hR.fixed hn hm P (hw.mono fun _ hh => hh.2)).mp hg)
  | succ r ih =>
    apply hR.from_steps hn
    intro x hx
    exact ih (Sparsify.divide ht (by decide : 0 < 2))
      (hs.mono fun j hj => hj _ (hx j)) (h.mono fun j hj => hj.diff (x j))
      (hR.step_small hn hg x)

end Coherent.Quotients.Fusion

end QGCT.Masking
