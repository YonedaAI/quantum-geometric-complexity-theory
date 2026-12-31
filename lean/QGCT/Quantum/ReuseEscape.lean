module

public import QGCT.Quantum.ReuseState
public import QGCT.Uniform.Search

/-!
# Escape from every fixed finite-dimensional sector at uniform positive bias
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding QGCT.Uniform QGCT.Uniform.Search
open InnerProductSpace ContinuousLinearMap Filter Finset
open scoped Classical ComplexConjugate InnerProductSpace

namespace QGCT.Quantum.Reuse

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ω : Form H}
variable (V : Submodule ℂ H) [FiniteDimensional ℂ V]

/-- A real scalar reading can be approximated, to every fixed
accuracy, by a finite Boolean combination of polynomial tests. -/
def Seen (f : Word → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ k, ∀ x y, Same base k x y → |f x - f y| ≤ ε

lemma Seen.add {f g : Word → ℝ} (hf : Seen f) (hg : Seen g) :
    Seen (fun x => f x + g x) := by
  intro ε hε
  obtain ⟨i,hi⟩ := hf _ (half_pos hε)
  obtain ⟨j,hj⟩ := hg _ (half_pos hε)
  refine ⟨max i j,?_⟩
  intro x y hxy
  have h₁ := abs_le.mp (hi x y fun a ha => hxy a (ha.trans_le (le_max_left _ _)))
  have h₂ := abs_le.mp (hj x y fun a ha => hxy a (ha.trans_le (le_max_right _ _)))
  exact abs_le.mpr ⟨by linarith only [h₁,h₂],by linarith only [h₁,h₂]⟩

lemma Seen.sum {ι : Type} {f : ι → Word → ℝ} (hf : ∀ i, Seen (f i)) (S : Finset ι) :
    Seen (fun x => ∑ i ∈ S, f i x) := by
  induction S using Finset.induction_on with
  | empty => exact fun _ h => ⟨0,fun _ _ _ => by simpa using h.le⟩
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hf i).add ih

/-- All fixed matrix coefficients are visible at every fixed
precision. There is no uniformity hypothesis in the probe vectors. -/
structure Reader (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  read : Word → Op H
  symmetric : ∀ x, (read x).toLinearMap.IsSymmetric
  contract : ∀ x v, ‖read x v‖ ≤ ‖v‖
  visible : ∀ (u : H) (f : H →L[ℂ] ℂ), Seen (fun x => (f (read x u)).re)

def State.column (h : State ω) (v : H) : H →L[ℂ] ℂ :=
  ({ toFun := fun u => ω (rankOne ℂ u v)
     map_add' := by intro u w;simp [h.1]
     map_smul' := by intro z u;simp [h.2.1] } : H →ₗ[ℂ] ℂ).mkContinuous ‖v‖ (fun u => by
    change ‖ω (rankOne ℂ u v)‖ ≤ _
    refine (h.2.2.1 _).trans ?_
    rw [norm_rankOne,mul_comm])

lemma Reader.seen (T : Reader H) (h : State ω) (Q : Op H) :
    Seen (fun x => (ω (Q * T.read x * V.starProjection)).re) := by
  let b := stdOrthonormalBasis ℂ V
  have hh := Seen.sum (fun i => T.visible (b i : H) ((h.column (b i : H)).comp Q)) univ
  convert hh using 1
  funext x
  rw [b.starProjection_eq_sum_rankOne,mul_sum,
    ← h.linear_apply,map_sum,Complex.re_sum]
  exact sum_congr rfl fun i _ => by
    change (ω ((Q * T.read x).comp (rankOne ℂ (b i : H) (b i : H)))).re = _
    rw [comp_rankOne]
    rfl

variable {A : Set Word} {T : Reader H} {δ ε : ℝ}

/-- A signed expectation with bias δ has success at least
(1+δ)/2. The same program state answers every tested word. -/
def Answer (T : Reader H) (A : Set Word) (δ : ℝ) (ω : Form H) (x : Word) :=
  (x ∈ A → δ ≤ (ω (T.read x)).re) ∧ (x ∉ A → (ω (T.read x)).re ≤ -δ)

def Solves (T : Reader H) (A : Set Word) (δ : ℝ) (ω : Form H) :=
  State ω ∧ ∀ x, Answer T A δ ω x

def Prefixes (T : Reader H) (A : Set Word) (δ : ℝ) (n : ℕ) (ω : Form H) :=
  State ω ∧ ∀ x, x.length ≤ n → Answer T A δ ω x

lemma Reader.near (T : Reader H) (h : State ω) :
    ∃ f : Word → ℝ, Seen f ∧ ∀ x,
      |(ω (T.read x)).re - f x| ≤ 1 - (ω V.starProjection).re := by
  have h₁ := T.seen V h 1
  simp only [one_mul] at h₁
  refine ⟨_,h₁.add (T.seen V h Vᗮ.starProjection),?_⟩
  intro x
  rw [h.decompose V (T.symmetric x),add_sub_cancel_left]
  exact h.abs_tail V (T.contract x)

/-- Every finite-dimensional sector misses at least δ mass when a
single program with bias δ answers a language outside uniform P. -/
theorem Solves.escape (hs : Solves T A δ ω) (ha : A ∉ P encBits) :
    (ω V.starProjection).re ≤ 1 - δ := by
  by_contra! hh
  obtain ⟨f,hf,he⟩ := T.near V hs.1
  obtain ⟨k,hk⟩ := hf (δ + (ω V.starProjection).re - 1) (by linarith)
  obtain ⟨x,y,_,_,hx,hy,hxy⟩ := split_atom base base_poly k ha Set.finite_empty
  linarith only [(hs.2 x).1 hx,(hs.2 y).2 hy,abs_le.mp (he x),
    abs_le.mp (he y),abs_le.mp (hk x y hxy),hh]

theorem Solves.singular (hs : Solves T A 1 ω) (ha : A ∉ P encBits) :
    (ω V.starProjection).re = 0 := by
  exact le_antisymm ((hs.escape V ha).trans_eq (sub_self 1)) (hs.1.project_nonneg V)

lemma closed_answers (T : Reader H) (A : Set Word) (δ : ℝ) (x : Word) :
    IsClosed {ω : Form H | Answer T A δ ω x} := by
  have hc : Continuous (fun ω : Form H => (ω (T.read x)).re) :=
    Complex.continuous_re.comp (continuous_apply _)
  unfold Answer
  rw [Set.ofPred_and]
  exact (closed_all fun _ => isClosed_le continuous_const hc).inter
    (closed_all fun _ => isClosed_le hc continuous_const)

lemma compact_prefix (T : Reader H) (A : Set Word) (δ : ℝ) (n : ℕ) :
    IsCompact {ω : Form H | Prefixes T A δ n ω} := by
  unfold Prefixes
  rw [Set.ofPred_and]
  exact compact_states.inter_right
    (closed_all fun x => closed_all fun _ => closed_answers T A δ x)

lemma Prefixes.mono {n m : ℕ} (h : Prefixes T A δ n ω) (hm : m ≤ n) :
    Prefixes T A δ m ω := ⟨h.1,fun x hx => h.2 x (hx.trans hm)⟩

/-- Closed extra conditions may constrain the program register
independently of the length horizon. -/
theorem compatible {K : Set (Form H)} (hK : IsClosed K) :
    (∀ n, ∃ ω ∈ K, Prefixes T A δ n ω) ↔ ∃ ω ∈ K, Solves T A δ ω := by
  constructor
  · intro h
    let F := fun n => K ∩ {ω | Prefixes T A δ n ω}
    have hc (n) : IsCompact (F n) := (compact_prefix T A δ n).inter_left hK
    have hd : Directed (· ⊇ ·) F := by
      intro n m
      refine ⟨max n m,?_,?_⟩
      · exact fun _ h => ⟨h.1,h.2.mono (le_max_left _ _)⟩
      exact fun _ h => ⟨h.1,h.2.mono (le_max_right _ _)⟩
    obtain ⟨ω,hω⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      F hd h hc (fun n => (hc n).isClosed)
    have hf : ∀ n, ω ∈ F n := Set.mem_iInter.mp hω
    exact ⟨ω,(hf 0).1,(hf 0).2.1,fun x => (hf x.length).2.2 x le_rfl⟩
  rintro ⟨ω,hω,hs⟩ n
  exact ⟨ω,hω,hs.1,fun x _ => hs.2 x⟩

/-- Uniform over all prefix-answering states at all sufficiently
large horizons, even when the states themselves change arbitrarily. -/
theorem escapes (T : Reader H) (ha : A ∉ P encBits) (hε : 0 < ε) (δ : ℝ) :
    ∀ᶠ n in atTop, ∀ ω, Prefixes T A δ n ω →
      (ω V.starProjection).re < 1 - δ + ε := by
  let K := {ω : Form H | 1 - δ + ε ≤ (ω V.starProjection).re}
  have hc : IsClosed K := isClosed_le continuous_const
    (Complex.continuous_re.comp (continuous_apply _))
  have hn : ¬ ∃ ω ∈ K, Solves T A δ ω := by
    rintro ⟨ω,hω,hs⟩
    exact (lt_add_of_pos_right (1-δ) hε).not_ge
      (le_trans (show 1-δ+ε ≤ (ω V.starProjection).re from hω) (hs.escape V ha))
  obtain ⟨n,he⟩ := not_forall.mp (mt (compatible hc).mp hn)
  filter_upwards [eventually_ge_atTop n] with m hm ω hω
  exact lt_of_not_ge fun hh => he ⟨ω,hh,hω.mono hm⟩

end QGCT.Quantum.Reuse
