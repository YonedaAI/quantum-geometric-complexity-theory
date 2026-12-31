module

public import QGCT.Masking.QueryCycleCoherent

/-!
# A physical family containing the sharp parity witnesses

The data below bound the initial one-norm and the one-norm of each
gate column in the query basis. They place no bound on workspace
size, initial support, gate sparsity or final measurement density.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Quantum Filter
open scoped Classical

namespace Coherent.Cycles

variable {n t : ℕ} {L B : ℝ}

theorem carrier_mass (s : Slot n) (x : Space n Bool) :
    ∑ i, ‖carrier s x i‖ = ∑ i, ‖x i‖ := by
  apply Fintype.sum_equiv ((frame_inv s).toPerm _)
  intro i
  change ‖changeFrame s x i‖ = ‖x (frame s i)‖
  simp [changeFrame]

theorem initial_mass (s : Plan n) : ∑ i, ‖initial s i‖ = 2 := by
  rw [initial,packet,carrier_mass,Fintype.sum_prod_type_right]
  norm_num [Fintype.sum_prod_type_right,home,norm_div,apply_ite Norm.norm]

theorem gates_columns (s : Plan n) (j : ℕ) :
    Columns (gates s j).toLinearEquiv.toLinearMap 1 := by
  intro i
  let e := EuclideanSpace.basisFun (Basis n) ℂ i
  change ∑ k, ‖carrier (s (j+1)) (carrier (s j) e) k‖ ≤ 1
  rw [carrier_mass,carrier_mass]
  simp [e,EuclideanSpace.basisFun_apply,apply_ite Norm.norm]

def GateCap (E : Experiment n t) (L B : ℝ) :=
  ∑ i, ‖E.x i‖ ≤ L ∧ Controlled E.U (fun _ => B) t

theorem GateCap.parity (s : Plan n) (t : ℕ) (hl : 2 ≤ L) (hb : 1 ≤ B) :
    GateCap (parityTest s t) L B := by
  refine ⟨(initial_mass s).le.trans hl,fun j _ => ⟨zero_le_one.trans hb,?_⟩⟩
  exact fun i => (gates_columns s j i).trans hb

theorem GateCap.mass {E : Experiment n t} (h : GateCap E L B) (hb : 0 ≤ B) :
    pathMass E.x (fun _ => B) t ≤ L*(2*B)^t := by
  rw [pathMass,prod_const,card_range]
  exact mul_le_mul_of_nonneg_right h.1 (by positivity)

theorem GateCap.bound {E : Experiment n t} (h : GateCap E L B) (hb : 0 ≤ B) :
    AcceptanceBudget E ((L*(2*B)^t)^2) := by
  apply Budget.weaken (budget E h.2)
  apply pow_le_pow_left₀ _ (h.mass hb)
  rw [pathMass,prod_const,card_range]
  positivity

end Coherent.Cycles

namespace Coherent.Mixed

variable {U : Schedule} {L B b : ℝ}

def physical (L B : ℝ) : Families := fun _ _ _ E => Cycles.GateCap E L B

theorem physical_parity (U : Schedule) (hl : 2 ≤ L) (hb : 1 ≤ B) :
    IncludesParity U (physical L B) :=
  Eventually.of_forall fun _ t _ _ s _ => Cycles.GateCap.parity s t hl hb

theorem path_bound {D : ℕ → ℕ} (hD : ∀ j, ∀ᶠ n in atTop, j * D n ≤ n)
    (hl : 0 ≤ L) (hb : 1 ≤ B) {a : ℝ} (ha : 1 < a) :
    ∀ᶠ n in atTop, ∀ t ≤ D n, (L * (2*B)^t)^2 ≤ a^n := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (max L (2*B)) (by norm_num : (1:ℝ) < 2)
  have hh : ∀ j, ∀ᶠ n in atTop, j * (m*(D n+1)*2) ≤ n := by
    intro j
    filter_upwards [hD (j*m*4),eventually_ge_atTop (j*m*4)] with n hn hg
    rw [show j * (m*(D n+1)*2) = j*m*2*D n + j*m*2 by ring]
    rw [show j*m*4*D n = 2*(j*m*2*D n) by ring] at hn
    omega
  filter_upwards [subexp hh ha] with n hn
  intro t ht
  apply le_trans _ hn
  rw [pow_mul,pow_mul,pow_succ' ((2:ℝ)^m)]
  have h₁ := (le_max_left L (2*B)).trans hm.le
  have h₂ := (le_max_right L (2*B)).trans hm.le
  have hp : 1 ≤ 2*B := by linarith
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul h₁ ((pow_le_pow_right₀ hp ht).trans (pow_le_pow_left₀ (by positivity) h₂ _))
    (by positivity) (by positivity)

theorem physical_tests (hp : 0 < b) (hu : PrefixSmall U b) (hl : 2 ≤ L) (hb : 1 ≤ B) :
    Compatible (doubled U) b (coherent U (physical L B) b) := by
  apply coherent_tests hp _ (physical_parity _ hl hb)
  · obtain ⟨D,hD,hd⟩ := hu
    intro a ha
    filter_upwards [hd,path_bound hD (by linarith : 0 ≤ L) hb ha] with n hn hr
    intro t c hc hpos hhi E he
    exact Cycles.Budget.weaken (Cycles.GateCap.bound he (zero_le_one.trans hb))
      (hr t (hn t c hc hpos hhi))
  obtain ⟨D,hD,hd⟩ := hu.capped
  exact ⟨D,hD,hd.mono fun _ hn d c hc => hn d c ⟨d,le_rfl,hc⟩⟩

end Coherent.Mixed

end QGCT.Masking
