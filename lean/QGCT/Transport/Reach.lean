module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# A finite closure test for joint input and output vectors
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Transport

open scoped InnerProductSpace ComplexConjugate
variable {V W Ω J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- Each step adds the images under the matched operators. It acts
on pairs in a direct sum, so correlations across columns are retained. -/
def grow (X Y : Ω → Module.End ℂ V) (R : Submodule ℂ (V × V)) :=
  R ⊔ ⨆ i, R.map ((X i).prodMap (Y i))

def Closed (X Y : Ω → Module.End ℂ V) (R : Submodule ℂ (V × V)) :=
  ∀ i (v : V × V), v ∈ R → (X i v.1, Y i v.2) ∈ R

def reach (X Y : Ω → Module.End ℂ V) (S P : J → V) : ℕ → Submodule ℂ (V × V)
  | 0 => Submodule.span ℂ (Set.range fun j => (S j,P j))
  | t+1 => grow X Y (reach X Y S P t)

def first (R : Submodule ℂ (V × V)) : R →ₗ[ℂ] V :=
  (LinearMap.fst ℂ V V).comp R.subtype

def second (R : Submodule ℂ (V × V)) : R →ₗ[ℂ] V :=
  (LinearMap.snd ℂ V V).comp R.subtype

/-- Both coordinates of a pair determine the pair. -/
def Clean (R : Submodule ℂ (V × V)) :=
  Function.Injective (first R) ∧ Function.Injective (second R)

variable {X Y : Ω → Module.End ℂ V} {S P : J → V} {R T : Submodule ℂ (V × V)}

omit [FiniteDimensional ℂ V] in
lemma grow_le : grow X Y R ≤ T ↔ R ≤ T ∧
    ∀ i (v : V × V), v ∈ R → (X i v.1, Y i v.2) ∈ T := by
  rw [grow, sup_le_iff, iSup_le_iff]
  constructor
  · exact fun ⟨h,k⟩ => ⟨h, fun i v hv => k i ⟨v,hv,rfl⟩⟩
  · rintro ⟨h,k⟩
    refine ⟨h, fun i => ?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact k i v hv

omit [FiniteDimensional ℂ V] in
lemma step (X Y : Ω → Module.End ℂ V) (R : Submodule ℂ (V × V)) : R ≤ grow X Y R :=
  le_sup_left

omit [FiniteDimensional ℂ V] in
lemma fixed : Closed X Y R ↔ grow X Y R = R :=
  ⟨fun h => le_antisymm (grow_le.mpr ⟨le_rfl,h⟩) (step _ _ _),
    fun h => (grow_le.mp h.le).2⟩

omit [FiniteDimensional ℂ V] in
lemma reach_contains (X Y : Ω → Module.End ℂ V) (S P : J → V) (t : ℕ) (j : J) :
    (S j, P j) ∈ reach X Y S P t := by
  induction t with
  | zero => exact Submodule.subset_span ⟨j,rfl⟩
  | succ t ih => exact step X Y _ ih

omit [FiniteDimensional ℂ V] in
lemma reach_le (h : Closed X Y T) (hv : ∀ j, (S j,P j) ∈ T) (t : ℕ) :
    reach X Y S P t ≤ T := by
  induction t with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hv j
  | succ t ih => exact grow_le.mpr ⟨ih,fun i x hx => h i x (ih hx)⟩

theorem grows {t : ℕ} (h : ¬ Closed X Y (reach X Y S P t)) :
    t < finrank ℂ (reach X Y S P t) := by
  induction t with
  | zero =>
    by_contra! hz
    have bot : reach X Y S P 0 = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hz)
    apply h
    rw [bot]
    intro i v hv
    have hv' : v = 0 := by simpa using hv
    rw [hv']
    simp
  | succ t ih =>
    have hn : ¬ Closed X Y (reach X Y S P t) := by
      intro hs
      exact h (by rw [reach, fixed.mp hs]; exact hs)
    have ht : reach X Y S P t < reach X Y S P (t+1) :=
      lt_of_le_of_ne (step X Y _) (fun he => hn (fixed.mpr he.symm))
    exact lt_of_le_of_lt (ih hn) (Submodule.finrank_lt_finrank_of_lt ht)

theorem closed_at {t : ℕ} (ht : finrank ℂ V ≤ t)
    (h : Clean (reach X Y S P t)) : Closed X Y (reach X Y S P t) := by
  by_contra hn
  exact (grows hn).not_ge ((LinearMap.finrank_le_finrank_of_injective h.1).trans ht)
end QGCT.Transport
