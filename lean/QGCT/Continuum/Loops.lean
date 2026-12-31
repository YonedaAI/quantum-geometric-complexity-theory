module

public import QGCT.Continuum.Normalize

/-!
# Density for every based special-unitary loop
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset
open QGCT.Torsion QGCT.Control

open QGCT.Ensemble

namespace QGCT.Continuum

open scoped Matrix.Norms.L2Operator
open Filter Topology CStarRing NormedSpace

open scoped Real

theorem norm_limit {α : Type*} {l : Filter α} {u v : α → ℂ} {A : Spin} (ha : Special A)
    (hu : Tendsto u l (𝓝 (A 0 0))) (hv : Tendsto v l (𝓝 (A 0 1))) :
    Tendsto (fun q => normalize (u q) (v q)) l (𝓝 A) := by
  have he := ((hu.norm.pow 2).add (hv.norm.pow 2)).sqrt
  have hm : radius (A 0 0) (A 0 1) ≠ 0 := by rw [radius,ha.unit,Real.sqrt_one]; exact one_ne_zero
  have hn := (he.inv₀ hm).smul (frame_limit hu hv)
  rw [← norm_original ha]
  exact hn

theorem based_mem {X : Board} (hx : Based X) : X ∈ closed := by
  let p : Profile := ⟨fun t => (X t 0 1).re,Complex.continuous_re.comp
    (X.continuous.matrix_elem 0 1)⟩
  let q : Profile := ⟨fun t => (X t 0 1).im,Complex.continuous_im.comp
    (X.continuous.matrix_elem 0 1)⟩
  have hp : ZeroEnds p := by simp [ZeroEnds,p,hx.2.1,hx.2.2]
  have hq : ZeroEnds q := by simp [ZeroEnds,q,hx.2.1,hx.2.2]
  obtain ⟨u,hu,h⟩ := mem_closure_iff_seq_limit.mp (dense_avoid hp hq)
  let G (n : ℕ) := adjust (p := u n) hx (hu n)
  suffices hG : Tendsto G atTop (𝓝 X) from
    closed_set.mem_of_tendsto hG (Eventually.of_forall fun n => adjust_mem hx (hu n))
  apply along
  intro t
  have ht : Tendsto Prod.snd (track t) (𝓝 t) := tendsto_snd
  have hp' := (h.fst_nhds.comp tendsto_fst).eval ht
  have hq' := (h.snd_nhds.comp tendsto_fst).eval ht
  have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hp'
  have hd := Complex.continuous_ofReal.continuousAt.tendsto.comp hq'
  have hv : Tendsto (fun w : ℕ × Site => blend (u w.1) w.2) (track t) (𝓝 (X t 0 1)) := by
    have he := hc.add (hd.mul_const Complex.I)
    have hr : (↑(p t):ℂ)+(q t:ℂ)*Complex.I = X t 0 1 := Complex.re_add_im _
    rw [← hr]
    exact he
  exact norm_limit (hx.1 t) ((X.continuous.matrix_elem 0 0).continuousAt.tendsto.comp ht) hv

end QGCT.Continuum
