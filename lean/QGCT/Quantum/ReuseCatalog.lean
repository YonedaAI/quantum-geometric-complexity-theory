module

public import QGCT.Quantum.ReuseEscape
public import QGCT.Uniform.Compact
import Mathlib.Data.Set.Finite.List

/-!
# A diagonal catalog of all uniform polynomial-time tests and sharp escape
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding QGCT.Uniform QGCT.Uniform.Search
open InnerProductSpace ContinuousLinearMap Filter Finset
open scoped Classical ComplexConjugate InnerProductSpace

namespace QGCT.Quantum.Reuse

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ω : Form H} {v : H} {A : Set Word} {T : Reader H} {δ ε : ℝ}

/-- The empty address abstains. A nonempty address designates the
clocked machine indexed by the length of its tail. -/
def positive (x : Word) := {p : Word | p ≠ [] ∧ x ∈ base p.tail.length}
def negative (x : Word) := {p : Word | p ≠ [] ∧ x ∉ base p.tail.length}

def catalog (x : Word) : Op Hilbert :=
  (detect (positive x)).observable - (detect (negative x)).observable

lemma catalog_apply (x p : Word) (v : Hilbert) :
    catalog x v p = if p = [] then 0 else
      if x ∈ base p.tail.length then v p else -v p := by
  change (detect (positive x)).observable v p - (detect (negative x)).observable v p = _
  by_cases hp : p = []
  · simp [positive,negative,hp,detect_value]
  by_cases hx : x ∈ base (p.length-1) <;> simp [positive,negative,hp,hx,detect_value]

lemma catalog_contraction (x : Word) (v : Hilbert) : ‖catalog x v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num)
  intro p
  rw [catalog_apply]
  split
  · simp
  split <;> simp

lemma catalog_symmetric (x : Word) : (catalog x).toLinearMap.IsSymmetric :=
  ((detect (positive x)).symmetric).sub ((detect (negative x)).symmetric)

lemma catalog_finite (v : Hilbert) (S : Finset Word) {x y : Word}
    (hxy : Same base (S.sup List.length + 1) x y) :
    catalog x (∑ p ∈ S, lp.single 2 p (v p)) =
      catalog y (∑ p ∈ S, lp.single 2 p (v p)) := by
  rw [map_sum,map_sum]
  refine sum_congr rfl fun p hp => ?_
  apply lp.ext
  funext q
  rw [catalog_apply,catalog_apply]
  by_cases h : q = p
  · subst q
    have hb := le_sup (f:=List.length) hp
    rw [hxy p.tail.length (by simp;omega)]
  simp [lp.single_apply, Pi.single_eq_of_ne h]

/-- A stronger form of visibility controlling each column in norm. -/
def Strong (D : Word → Op H) :=
  ∀ v : H, ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x y, Same base k x y → ‖D x v - D y v‖ ≤ ε

lemma Strong.seen {D : Word → Op H} (hs : Strong D)
    (v : H) (f : H →L[ℂ] ℂ) : Seen (fun x => (f (D x v)).re) := by
  intro ε hε
  have hp : 0 < ‖f‖ + 1 := by positivity
  obtain ⟨k,hk⟩ := hs v _ (div_pos hε hp)
  refine ⟨k,?_⟩
  intro x y hxy
  rw [← Complex.sub_re,← map_sub]
  refine (Complex.abs_re_le_norm _).trans ((f.le_opNorm _).trans ?_)
  have ht := (le_div_iff₀ hp).mp (hk x y hxy)
  linarith only [ht,norm_nonneg (D x v - D y v)]

theorem catalog_strong : Strong catalog := by
  intro v ε hε
  obtain ⟨S,hS⟩ := (Metric.tendsto_nhds.mp
    (lp.hasSum_single (by norm_num) v) _ (half_pos hε)).exists
  rw [dist_eq_norm,norm_sub_rev] at hS
  refine ⟨S.sup List.length + 1,?_⟩
  intro x y hxy
  let u : Hilbert := ∑ p ∈ S, lp.single 2 p (v p)
  have he : catalog x u = catalog y u := catalog_finite v S hxy
  have hu : ‖v-u‖ < ε/2 := hS
  have hs : catalog x v - catalog y v = catalog x (v-u) - catalog y (v-u) := by
    rw [map_sub,map_sub,he,sub_sub_sub_cancel_right]
  rw [hs]
  refine (norm_sub_le _ _).trans ?_
  linarith only [catalog_contraction x (v-u),catalog_contraction y (v-u),hu]

def universal : Reader Hilbert :=
  ⟨catalog,catalog_symmetric,catalog_contraction,catalog_strong.seen⟩

def atCode (p : Word) : Hilbert := lp.single 2 p 1

@[simp] lemma norm_atCode (p : Word) : ‖atCode p‖ = 1 := by
  rw [atCode,lp.norm_single (by norm_num)]
  norm_num

lemma expect_code (p x : Word) :
    (vector (atCode p) (universal.read x)).re =
      if p = [] then 0 else if x ∈ base p.tail.length then 1 else -1 := by
  change (inner ℂ (lp.single 2 p (1:ℂ)) (catalog x (atCode p))).re = _
  rw [lp.inner_single_left,catalog_apply]
  simp [atCode,RCLike.inner_apply]
  split_ifs <;> simp

def address (i : ℕ) : Word := true :: List.replicate i false

theorem indexed (i : ℕ) : Solves universal (base i) 1 (vector (atCode (address i))) := by
  refine ⟨vector_state (by simp),?_⟩
  intro x
  unfold Answer
  rw [expect_code]
  simp [address]
  split <;> simp_all

theorem poly_address (h : A ∈ P encBits) :
    ∃ p, Solves universal A 1 (vector (atCode p)) := by
  obtain ⟨i,rfl⟩ := exhaustive h
  exact ⟨_,indexed i⟩

theorem finite (A : Set Word) (n : ℕ) :
    ∃ p, Prefixes universal A 1 n (vector (atCode p)) := by
  let L := A ∩ {x : Word | x.length ≤ n}
  have h : L.Finite := (List.finite_length_le Bool n).subset Set.inter_subset_right
  obtain ⟨p,hp,ht⟩ := poly_address (h.mem_P (enc:=encBits))
  refine ⟨p,hp,?_⟩
  intro x hx
  simpa [Answer,L,hx] using ht x

/-- Every language has a state in the compact closure. Exact answers
outside P require zero mass on every finite-dimensional sector. -/
theorem global (A : Set Word) : ∃ ω, Solves universal A 1 ω := by
  suffices h : ∃ ω ∈ Set.univ, Solves universal A 1 ω by
    exact ⟨_,h.choose_spec.2⟩
  apply (compatible isClosed_univ).mp
  intro n
  obtain ⟨p,hp⟩ := finite A n
  exact ⟨_,Set.mem_univ _,hp⟩

def mix (δ : ℝ) (ω μ : Form H) : Form H :=
  fun A => (δ:ℂ) * ω A + ((1-δ:ℝ):ℂ) * μ A

lemma mix_re (ω μ : Form H) (B : Op H) :
    (mix δ ω μ B).re = δ * (ω B).re + (1-δ)*(μ B).re := by
  simp [mix,Complex.mul_re]

lemma State.mix {μ : Form H} (h : State ω) (hm : State μ) (hδ : 0 ≤ δ) (hu : δ ≤ 1) :
    State (Reuse.mix δ ω μ) := by
  have hc : 0 ≤ 1-δ := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro A B
    unfold Reuse.mix
    rw [h.1,hm.1]
    ring
  · intro z A
    unfold Reuse.mix
    rw [h.2.1,hm.2.1]
    ring
  · intro A
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hδ,abs_of_nonneg hc]
    linarith only [mul_le_mul_of_nonneg_left (h.2.2.1 A) hδ,
      mul_le_mul_of_nonneg_left (hm.2.2.1 A) hc]
  intro A c hh
  rw [mix_re]
  linarith only [mul_le_mul_of_nonneg_left (h.2.2.2 A c hh) hδ,
    mul_le_mul_of_nonneg_left (hm.2.2.2 A c hh) hc]

def sector (v : H) : Submodule ℂ H := Submodule.span ℂ {v}

instance finite_sector (v : H) : FiniteDimensional ℂ (sector v) := by
  unfold sector
  infer_instance

lemma in_sector (hv : ‖v‖ = 1) : (vector v (sector v).starProjection).re = 1 := by
  rw [vector_project]
  have hh : v ∈ sector v := Submodule.subset_span (Set.mem_singleton _)
  rw [(sector v).starProjection_eq_self_iff.mpr hh,hv,one_pow]

theorem sharp (ha : A ∉ P encBits) (hδ : 0 ≤ δ) (hu : δ ≤ 1) :
    ∃ ω, Solves universal A δ ω ∧
      (ω (sector (atCode [])).starProjection).re = 1-δ := by
  obtain ⟨ω,hs⟩ := global A
  let μ := vector (atCode [])
  refine ⟨mix δ ω μ,⟨hs.1.mix (vector_state (by simp)) hδ hu,?_⟩,?_⟩
  · intro x
    have hv : (μ (universal.read x)).re = 0 := by simp [μ,expect_code]
    unfold Answer
    rw [mix_re,hv,mul_zero,add_zero]
    exact ⟨fun hx => by linarith only [mul_le_mul_of_nonneg_left ((hs.2 x).1 hx) hδ],
      fun hx => by linarith only [mul_le_mul_of_nonneg_left ((hs.2 x).2 hx) hδ]⟩
  rw [mix_re,hs.singular _ ha,show (μ (sector (atCode [])).starProjection).re = 1 from
    in_sector (by simp)]
  ring

/-- For every finite horizon the same retained mass is attained
by a mixture of just two vector states. -/
theorem sharp_prefix (A : Set Word) (n : ℕ) (hδ : 0 ≤ δ) (hu : δ ≤ 1) :
    ∃ p, let ω := mix δ (vector (atCode p)) (vector (atCode []))
         Prefixes universal A δ n ω ∧
           1-δ ≤ (ω (sector (atCode [])).starProjection).re := by
  obtain ⟨p,hp⟩ := finite A n
  refine ⟨p,⟨hp.1.mix (vector_state (by simp)) hδ hu,?_⟩,?_⟩
  · intro x hx
    unfold Answer
    rw [mix_re,expect_code [] x,ite_eq_left rfl,mul_zero,add_zero]
    exact ⟨fun h => by linarith only [mul_le_mul_of_nonneg_left ((hp.2 x hx).1 h) hδ],
      fun h => by linarith only [mul_le_mul_of_nonneg_left ((hp.2 x hx).2 h) hδ]⟩
  rw [mix_re,in_sector (norm_atCode []),mul_one]
  exact le_add_of_nonneg_left (mul_nonneg hδ (hp.1.project_nonneg _))

end QGCT.Quantum.Reuse
