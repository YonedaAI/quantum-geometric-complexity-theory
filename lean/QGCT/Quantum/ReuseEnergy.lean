module

public import QGCT.Quantum.ReuseCatalog
public import QGCT.Prefix.Complete
import Mathlib.Data.Set.Finite.List

/-!
# Cross-length program energy, SAT equivalence and separate-length controls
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

/-- Truncations of the nonnegative energy obtained by charging
one unit for each missed sector, counting the probability of a miss. -/
def energy (W : ℕ → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (W i)]
    (ω : Form H) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, (1 - (ω (W i).starProjection).re)

/-- At fixed positive bias outside P, even one bounded truncation
eventually exceeds any given budget, uniformly over programs. -/
theorem diverges (T : Reader H) (W : ℕ → Submodule ℂ H) [∀ i, FiniteDimensional ℂ (W i)]
    (ha : A ∉ P encBits) (hδ : 0 < δ) (B : ℝ) :
    ∃ k, ∀ᶠ n in atTop, ∀ ω, Prefixes T A δ n ω → B < energy W ω k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (B / (δ/2))
  have hd := half_pos hδ
  have hh : ∀ᶠ n in atTop, ∀ i ∈ range k, ∀ ω, Prefixes T A δ n ω →
      (ω (W i).starProjection).re < 1 - δ + δ/2 :=
    (eventually_all_finset _).mpr fun i _ => escapes (W i) T ha hd δ
  refine ⟨k,?_⟩
  filter_upwards [hh] with n hn ω hω
  refine ((div_lt_iff₀ hd).mp hk).trans_le ?_
  rw [← card_range k,← nsmul_eq_mul,← sum_const]
  simp only [energy,card_range]
  exact sum_le_sum fun i hi => by linarith only [hn i hi ω hω]

/-- The subspace spanned by addresses of length at most i. -/
def short (i : ℕ) : Submodule ℂ Hilbert :=
  Submodule.span ℂ (atCode '' {p : Word | p.length ≤ i})

instance finite_short (i : ℕ) : FiniteDimensional ℂ (short i) :=
  FiniteDimensional.span_of_finite ℂ ((List.finite_length_le Bool i).image atCode)

lemma code_mass (p : Word) (i : ℕ) :
    (vector (atCode p) (short i).starProjection).re = if p.length ≤ i then 1 else 0 := by
  rw [vector_project]
  split
  · next hi =>
    have hp : atCode p ∈ short i := Submodule.subset_span ⟨_,hi,rfl⟩
    rw [(short i).starProjection_eq_self_iff.mpr hp,norm_atCode,one_pow]
  next hi =>
    have hh : short i ≤ (sector (atCode p))ᗮ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨q,hq,rfl⟩
      have hn : q ≠ p := fun h => hi (h ▸ hq)
      apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      simp [atCode,lp.inner_single_left,lp.single_apply,Pi.single_eq_of_ne hn]
    have hv : atCode p ∈ (short i)ᗮ := by
      apply ((short i).mem_orthogonal _).mpr
      intro u hu
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hh hu)
    rw [(short i).starProjection_apply_eq_zero_iff.mpr hv]
    norm_num

/-- On each basis program the truncated energy is exactly truncated
address length, including for duplicated machine descriptions. -/
theorem code_energy (p : Word) (k : ℕ) :
    energy short (vector (atCode p)) k = (min k p.length : ℕ) := by
  have he : (range k).filter (fun i => i < p.length) = range (min k p.length) := by
    ext
    simp [lt_min_iff]
  calc
    _ = ∑ i ∈ range k, if i < p.length then (1:ℝ) else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [code_mass]
      split_ifs <;> norm_num <;> omega
    _ = _ := by rw [← sum_filter,he];simp

/-- A uniform lower bound must hold for every successful program.
Each easy language also has exact programs of arbitrarily high energy. -/
theorem redundant (ha : A ∈ P encBits) (n : ℕ) :
    ∃ p, Solves universal A 1 (vector (atCode p)) ∧
      energy short (vector (atCode p)) n = n := by
  obtain ⟨i,hi,h⟩ := UniformDiagonalization.exists_setOf_pIndexed_eq ha n
  refine ⟨address i,h ▸ indexed i,?_⟩
  rw [code_energy,min_eq_left (by simp [address];omega)]

lemma Solves.prefix (h : Solves T A 1 ω) (hδ : δ ≤ 1) (n : ℕ) :
    Prefixes T A δ n ω := by
  refine ⟨h.1,fun x _ => ⟨fun hx => hδ.trans ((h.2 x).1 hx),?_⟩⟩
  exact fun hx => ((h.2 x).2 hx).trans (neg_le_neg hδ)

/-- Nonvacuous equivalence. Each prefix is exactly realizable by a
unit vector. A bounded energy implementation across all horizons
exists exactly in the uniform polynomial-time case. -/
theorem energy_iff (A : Set Word) (hδ : 0 < δ) (hu : δ ≤ 1) :
    A ∉ P encBits ↔
      ∀ B : ℝ, ∃ k, ∀ᶠ n in atTop, ∀ ω, Prefixes universal A δ n ω → B < energy short ω k := by
  refine ⟨fun ha => diverges universal short ha hδ,?_⟩
  intro h ha
  obtain ⟨p,hp⟩ := poly_address ha
  obtain ⟨k,hk⟩ := h p.length
  obtain ⟨n,hn⟩ := hk.exists
  have hb := hn _ (hp.prefix hu n)
  rw [code_energy] at hb
  exact hb.not_ge (by exact_mod_cast min_le_right k p.length)

theorem sat_energy (hδ : 0 < δ) (hu : δ ≤ 1) :
    YonedaAI.UniformGoal ↔
      ∀ B : ℝ, ∃ k, ∀ᶠ n in atTop, ∀ ω,
        Prefixes universal Prefix.sat.language δ n ω → B < energy short ω k :=
  Prefix.uniform_sat.trans (energy_iff _ hδ hu)

open Turing.MultiTapeTM

/-- A decidable language constant at every length. It disagrees
with machine i on the all-zero word of length i. -/
def tally : Set Word := {x | x.map (fun _ => false) ∉ base x.length}

theorem tally_decidable : IsDecidable tally encBits := by
  have hm : Computable (fun x : Word => x.map (fun _ => false)) :=
    (Primrec.list_map Primrec.id (Primrec.const false).to₂).to_comp
  have h : ComputablePred (· ∈ tally) :=
    (ComputablePred.eq (uniform.comp (Computable.list_length.pair hm)) (Computable.const true)).not
  refine isDecidable_iff.mpr ⟨fun x => decide (x ∈ tally),?_,fun x => by simp⟩
  refine isComputable_of_computable_enc _
    (h.decide.cond (Computable.const (encBool true)) (Computable.const (encBool false))) ?_
  intro x
  change (bif decide (x ∈ tally) then _ else _) = _
  by_cases hx : x ∈ tally <;> simp [hx]

theorem tally_hard : tally ∉ P encBits := by
  intro h
  obtain ⟨i,hi⟩ := exhaustive h
  let x : Word := List.replicate i false
  have hh : x ∈ tally ↔ x ∉ tally := by
    change x.map (fun _ => false) ∉ base x.length ↔ _
    rw [List.map_const',show x.length = i by simp [x],hi]
  exact iff_not_self hh

theorem tally_level {x y : Word} (h : x.length = y.length) :
    x ∈ tally ↔ y ∈ tally := by
  simp [tally,List.map_const',h]

def LevelAnswer (T : Reader H) (A : Set Word) (δ : ℝ) (n : ℕ) (ω : Form H) :=
  State ω ∧ ∀ x, x.length = n → Answer T A δ ω x

/-- Two fixed basis programs suffice at each length. The same language
forces divergence in every positive-bias prefix implementation. -/
theorem tally_pair :
    ∃ p q, ∀ n, LevelAnswer universal tally 1 n (vector (atCode p)) ∨
      LevelAnswer universal tally 1 n (vector (atCode q)) := by
  have hu : (Set.univ : Set Word) ∈ P encBits := by
    simpa using compl_mem_P (empty_mem_P (α:=Word) (enc:=encBits))
  obtain ⟨p,hp⟩ := poly_address hu
  obtain ⟨q,hq⟩ := poly_address empty_mem_P
  refine ⟨p,q,fun n => ?_⟩
  let y : Word := List.replicate n false
  have he (x : Word) (hx : x.length = n) : x ∈ tally ↔ y ∈ tally :=
    tally_level (by simp [y,hx])
  by_cases hy : y ∈ tally
  · exact Or.inl ⟨hp.1,fun x hx => by simpa [Answer,he x hx,hy] using hp.2 x⟩
  exact Or.inr ⟨hq.1,fun x hx => by simpa [Answer,he x hx,hy] using hq.2 x⟩

end QGCT.Quantum.Reuse
