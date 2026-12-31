module

public import QGCT.Contextual.Marginal
public import QGCT.Contextual.Incidence

/-!
# From imperfect measurements on wire pools to calibrated charges

An operation is paid only at the pool of its arguments. Supermodularity
of ranks implies the same budget in every larger context. A separate
realization predicate allows the endpoint half when diminishing returns
are supplied independently.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Module

namespace QGCT.ProjectiveLift

variable {n b : ℕ} {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {δ : ℝ} (L : ProjectiveLift (BooleanFunction n) 𝕜 H δ)

def charge (s : Pool n) := L.rank Set.univ - L.rank sᶜ

variable [FiniteDimensional 𝕜 H]

theorem charge_mono (hd : δ < 1) : Monotone L.charge :=
  fun _ _ h => Nat.sub_le_sub_left (L.rank_mono hd (Set.compl_subset_compl.mpr h)) _

theorem charge_eq (hd : δ < 1) (s : Pool n) :
    L.charge s + L.rank sᶜ = L.rank Set.univ :=
  Nat.sub_add_cancel (L.rank_mono hd (Set.subset_univ _))

theorem charge_submodular (hd : δ < 1/2) (s t : Pool n) :
    L.charge (s ∪ t) + L.charge (s ∩ t) ≤ L.charge s + L.charge t := by
  have h := L.rank_supermodular hd (A := sᶜ) (B := tᶜ) (C := (s ∩ t)ᶜ)
    (Set.compl_subset_compl.mpr Set.inter_subset_left)
    (Set.compl_subset_compl.mpr Set.inter_subset_right)
  rw [← Set.compl_union] at h
  have h' := L.charge_eq (by linarith : δ < 1)
  have h₁ := h' s
  have h₂ := h' t
  have h₃ := h' (s ∩ t)
  have h₄ := h' (s ∪ t)
  omega

def toSubmodPrice (hd : δ < 1/2) (hf : L.charge (inputs n) = 0)
    (hs : ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
      L.charge (insert (applyGate o v) (Set.range v)) ≤ L.charge (Set.range v) + b) :
    SubmodPrice n b where
  value := L.charge
  mono := L.charge_mono (by linarith)
  free := hf
  submod := L.charge_submodular hd
  step s o v hv := by
    have h : Set.range v ⊆ s := Set.range_subset_iff.mpr hv
    have hu := L.charge_submodular hd s (insert (applyGate o v) (Set.range v))
    rw [Set.union_insert, Set.union_eq_self_of_subset_right h] at hu
    have hl := L.charge_mono (by linarith : δ < 1) (Set.subset_inter h
      (Set.subset_insert (applyGate o v) (Set.range v)))
    specialize hs o v
    omega

end QGCT.ProjectiveLift

namespace QGCT.Contextual

variable {n b : ℕ} {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {δ : ℝ} (L : ProjectiveLift (BooleanFunction n) 𝕜 H δ) (p : SubmodPrice n b)

def Realizes : Prop := ∀ s, p.value s + L.rank sᶜ = L.rank Set.univ

def test (s : Pool n) : End 𝕜 H := L.obs sᶜ

theorem test_proj (s : Pool n) : (test L s).IsSymmetricProjection := L.project _

theorem test_near (hd : δ ≤ 1/2) {s t : Pool n} (h : s ⊆ t) : Near (test L t) (test L s) :=
  fun x hx => (L.gap (Set.compl_subset_compl.mpr h) x hx).trans
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem test_product (hd : δ ≤ 1/2) (s t : Pool n) (y : H)
    (hy : y ∈ LinearMap.range (test L t)) :
    ‖test L (s ∪ t) y - test L s y‖ ≤ (1/2:ℝ)*‖y‖ := by
  unfold test at *
  rw [Set.compl_union]
  have h := L.defect sᶜ tᶜ y
  rw [Angles.fixed (L.project _) hy] at h
  exact h.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

variable [FiniteDimensional 𝕜 H]

def residual (t u s : Pool n) := rem (test L (t ∪ u)) (test L (t ∪ s))

theorem residual_proj (t u s : Pool n) : (residual L t u s).IsSymmetricProjection :=
  rem_proj _ (test_proj _ _)

theorem residual_cost (hd : δ ≤ 1/2) (h : Realizes L p)
    {t u s : Pool n} (hs : s ⊆ u) :
    tr (residual L t u s) = (p.gain t u : ℝ) - p.gain t s := by
  have he (v : Pool n) : tr (test L (t ∪ v)) + (p.value t:ℝ) + p.gain t v = L.rank Set.univ := by
    rw [tr_proj (test_proj _ _)]
    change (L.rank (t ∪ v)ᶜ : ℝ) + _ + _ = _
    rw [add_assoc, ← Nat.cast_add, p.gain_eq, add_comm]
    exact_mod_cast h (t ∪ v)
  have hh := test_near L hd (Set.union_subset_union_right t hs)
  rw [residual, rem_trace hh (test_proj _ _)]
  linarith only [he u, he s]

theorem residual_on (hd : δ ≤ 1/2) {s v u : Pool n} (t : Pool n) (hv : s ⊆ v) (hu : s ⊆ u) :
    2/3 * tr (residual L t u v) ≤ tr (residual L t u s * residual L t u v) :=
  incidence (test_proj _ _) (test_proj _ _) (test_proj _ _)
    (test_near L hd (Set.union_subset_union_right t hu))
    (test_near L hd (Set.union_subset_union_right t hv))

theorem residual_off (hd : δ ≤ 1/2) {s v u : Pool n} (t : Pool n) (hu : s ∪ v ⊆ u) :
    tr (residual L t u s * residual L t u v) ≤ 5/8 * tr (residual L t u v) +
      10 * tr (residual L t u (s ∪ v)) := by
  apply nonincidence (test_proj _ _) (test_proj _ _) (test_proj _ _) (test_proj _ _)
    (test_near L hd (Set.union_subset_union_right t hu))
  have h : (t ∪ s) ∪ (t ∪ v) = t ∪ (s ∪ v) := by
    ext
    simp only [Set.mem_union]
    tauto
  have he := test_product L hd (t ∪ s) (t ∪ v)
  rw [h] at he
  exact he

end QGCT.Contextual
