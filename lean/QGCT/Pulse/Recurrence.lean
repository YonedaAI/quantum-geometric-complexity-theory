module

public import QGCT.Pulse.Uniform
public import Mathlib.Topology.UrysohnsLemma

/-!
# Every open target is hit within a bounded time from every phase
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Finset Filter Topology

namespace QGCT.Pulse

open MeasureTheory UnitAddTorus

variable {ι : Type*} [Fintype ι]

variable {u : UnitAddTorus ι} {S : Set (UnitAddTorus ι)}

theorem witness (hs : IsOpen S) (he : S.Nonempty) :
    ∃ f : Test ι, space f ≠ 0 ∧ ∀ x ∉ S, f x = 0 := by
  obtain ⟨y,hy⟩ := he
  have hd : Disjoint Sᶜ {y} := Set.disjoint_singleton_right.mpr (Set.notMem_compl_iff.mpr hy)
  obtain ⟨f,hf,ht,h⟩ := exists_continuous_zero_one_of_isClosed hs.isClosed_compl
    isClosed_singleton hd
  refine ⟨⟨fun x => (f x:ℂ),by fun_prop⟩,?_,?_⟩
  · have ht' : f y = 1 := ht (Set.mem_singleton y)
    have hp := f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (μ := haar ι) (HasCompactSupport.of_compactSpace f) (fun x => (h x).1)
      (show f y ≠ 0 by rw [ht']; exact one_ne_zero)
    change (∫ x, (f x:ℂ) ∂haar ι) ≠ 0
    have hi : (∫ x, (f x:ℂ) ∂haar ι) = Complex.ofReal (∫ x, f x ∂haar ι) :=
      integral_ofReal (𝕜 := ℂ) (μ := haar ι) (f := f)
    rw [hi]
    exact Complex.ofReal_ne_zero.mpr hp.ne'
  intro x hx
  have hx' : f x = 0 := hf hx
  change (f x:ℂ) = 0
  rw [hx',Complex.ofReal_zero]

theorem recurring (hu : Aperiodic u) (hs : IsOpen S) (he : S.Nonempty) :
    ∃ N : ℕ, ∀ x, ∃ j ≤ N, x + j • u ∈ S := by
  obtain ⟨f,hf,h⟩ := witness hs he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp (uniform hu f) ‖space f‖ (norm_pos_iff.mpr hf)
  refine ⟨N,fun x => ?_⟩
  by_contra! hn
  have ha : avg u N f x = 0 := by
    rw [avg_apply,sum_eq_zero (fun j hj => h _ (hn j (Nat.le_of_lt_succ (mem_range.mp hj)))),
      zero_div]
  have hb := hN N le_rfl
  rw [dist_zero_right] at hb
  have hc := ((diff u N f).norm_coe_le_norm x).trans_lt hb
  rw [diff_apply,ha,zero_sub,norm_neg] at hc
  exact (lt_irrefl _) hc

theorem syndetic (hu : Aperiodic u) (hs : IsOpen S) (he : S.Nonempty) :
    ∃ N : ℕ, ∀ k : ℕ, ∃ n ∈ Icc k (k+N), n • u ∈ S := by
  obtain ⟨N,hN⟩ := recurring hu hs he
  refine ⟨N,fun k => ?_⟩
  obtain ⟨j,hj,h⟩ := hN (k • u)
  exact ⟨k+j,mem_Icc.mpr (by omega),by rwa [add_smul]⟩

end QGCT.Pulse
