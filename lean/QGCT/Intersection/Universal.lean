module

public import QGCT.Intersection.Necessity
public import QGCT.Intersection.Prices

/-!
# Sharp universality with arbitrary common integer multiplicities
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Module Finset

namespace QGCT.Intersection

variable {X I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v w : H}

variable {δ : ℝ}

def raise {d : ℝ} (L : ProjectiveLift X ℝ H d) (h : d ≤ δ) : ProjectiveLift X ℝ H δ where
  obs := L.obs
  project := L.project
  nonneg := L.nonneg.trans h
  defect A B x := (L.defect A B x).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

def Possible (Y : Type) (r : Set Y → ℕ) (d : ℝ) : Prop :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E),
    FiniteDimensional ℝ E ∧ ∃ L : ProjectiveLift Y ℝ E d, L.rank = r

def EveryRank (d : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (r : Set Y → ℕ), Monotone r → Possible Y r d

def ScaledRanks (d : ℝ) : Prop :=
  ∀ (Y : Type) [Fintype Y] (r : Set Y → ℕ), Monotone r →
    ∃ c : ℕ, 0 < c ∧ Possible Y (fun A => r A * c) d

theorem sufficient (h : sharp ≤ δ) : EveryRank δ := by
  intro Y _ r hr
  obtain ⟨L,hl⟩ := realize hr
  exact ⟨Stack (Space Y) (r Set.univ), inferInstance, inferInstance, inferInstance,
    raise L h, hl⟩

theorem scalable (h : EveryRank δ) : ScaledRanks δ := by
  intro Y _ r hr
  exact ⟨1,by decide, by simpa using h Y r hr⟩

theorem necessary_of_finite (h : ∀ t : ℕ, 1 ≤ t → (t:ℝ)*(sharp-δ) ≤ 6) :
    sharp ≤ δ := by
  by_contra! he
  obtain ⟨t,ht⟩ := exists_nat_gt (6/(sharp-δ))
  have hp : 0 < sharp-δ := sub_pos.mpr he
  have ht' : (0:ℝ) < t := lt_trans (by positivity) ht
  have h₀ : 0 < t := by exact_mod_cast ht'
  exact (h t h₀).not_gt ((div_lt_iff₀ hp).mp ht)

theorem necessary (h : ScaledRanks δ) : sharp ≤ δ := by
  apply necessary_of_finite
  intro t ht
  let Y := Fin (t^2) × Fin (t^3)
  let r : Set Y → ℕ := fun A => if A.Nonempty then 1 else 0
  have hr : Monotone r := by
    intro A B hab
    by_cases ha : A.Nonempty
    · simp [r,ha,ha.mono hab]
    · simp [r,ha]
  obtain ⟨c,hc,E,hE,hI,hF,L,hl⟩ := h Y r hr
  exact finite_necessity ht L (Function.Embedding.refl _) (by simp [hl,r]) hc
    (fun A ha => by simp [hl,r,ha])

theorem universal_iff : EveryRank δ ↔ Real.sqrt 3 - 1 ≤ δ :=
  ⟨fun h => necessary (scalable h), sufficient⟩

theorem scaled_iff : ScaledRanks δ ↔ Real.sqrt 3 - 1 ≤ δ :=
  ⟨necessary,fun h => scalable (sufficient h)⟩
end QGCT.Intersection
