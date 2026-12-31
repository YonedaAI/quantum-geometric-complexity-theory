module

public import QGCT.Ensemble.Angle

/-!
# Independent control from a noncentral coordinate
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset Real
open QGCT.Torsion QGCT.Control

namespace QGCT.Ensemble

structure Family (I : Type*) where
  runs : Submonoid (I → Spin)
  valid : ∀ {f}, f ∈ runs → ∀ i, Special (f i)
  reverse : ∀ {f}, f ∈ runs → star f ∈ runs

variable {I : Type*} {F : Family I} {i j : I} {K : Set I}
  {f g : I → Spin} {A B : Spin}

def Surjects (F : Family I) (i : I) :=
  ∀ A, Special A → ∃ f ∈ F.runs, f i = A

def Pin (F : Family I) (i : I) (K : Set I) (A : Spin) :=
  ∃ f ∈ F.runs, f i = A ∧ ∀ j ∈ K, f j = 1

def Isolates (F : Family I) (i : I) (K : Set I) :=
  ∀ A, Special A → Pin F i K A

def pulse (f g : I → Spin) (i : I) := bracket (f i) (g i)

theorem pulse_mem (hf : f ∈ F.runs) (hg : g ∈ F.runs) : pulse f g ∈ F.runs :=
  F.runs.mul_mem (F.runs.mul_mem (F.runs.mul_mem hf hg) (F.reverse hf)) (F.reverse hg)

theorem quiet_left (ha : Central A) (hb : Special B) : bracket A B = 1 := by
  rcases ha with rfl|rfl <;> simp [bracket,other hb.1]

theorem quiet_right (ha : Special A) (hb : Central B) : bracket A B = 1 := by
  rcases hb with rfl|rfl <;> simp [bracket,other ha.1]

theorem Pin.change (hp : Pin F i K A) (hi : Surjects F i) (hb : Special B)
    (he : half A = half B) : Pin F i K B := by
  obtain ⟨f,hf,rfl,hk⟩ := hp
  obtain ⟨V,hv,he⟩ := same_trace (F.valid hf i) hb he
  obtain ⟨g,hg,rfl⟩ := hi V hv
  refine ⟨g*f*star g,F.runs.mul_mem (F.runs.mul_mem hg hf) (F.reverse hg),he,?_⟩
  intro j hj
  change g j * f j * (g j)ᴴ = 1
  rw [hk j hj,mul_one,other (F.valid hg j).1]

theorem Pin.pow (hp : Pin F i K A) (n : ℕ) : Pin F i K (A^n) := by
  obtain ⟨f,hf,rfl,hk⟩ := hp
  refine ⟨f^n,F.runs.pow_mem hf n,Pi.pow_apply _ _ _,?_⟩
  intro j hj
  simp [hk j hj]

theorem subangle (ha : Special A) (hn : ¬ Central A) (x : ℝ) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ 2*(half A)^2-1 ≤ cos (x/n) := by
  have hd := sub_pos.mpr (strict ha hn)
  obtain ⟨n,hn⟩ := exists_nat_gt (|x| / (1-(half A)^2))
  have hp : 0 < (n:ℝ) := (div_nonneg (abs_nonneg _) hd.le).trans_lt hn
  have he : |x/n| < 1-(half A)^2 := by
    rw [abs_div,abs_of_pos hp,div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ hd).mp hn
  refine ⟨n,hp,le_trans ?_ one_sub_sq_div_two_le_cos⟩
  nlinarith [sq_abs (x/n),abs_nonneg (x/n),sq_nonneg (half A)]

theorem isolate (hi : Surjects F i) (hf : f ∈ F.runs)
    (ha : ¬ Central (f i)) (hk : ∀ j ∈ K, Central (f j)) : Isolates F i K := by
  intro A hA
  obtain ⟨n,hn,hu⟩ := subangle (F.valid hf i) ha (angle A)
  obtain ⟨X,hx,he⟩ := attainable (F.valid hf i) ha hu (cos_le_one _)
  obtain ⟨g,hg,rfl⟩ := hi X hx
  have hc : Pin F i K (bracket (f i) (g i)) :=
    ⟨pulse f g,pulse_mem hf hg,rfl,fun j hj => quiet_left (hk j hj) (F.valid hg j)⟩
  have ht := (hc.change hi (tilt_special (angle A/n)) (he.trans (half_tilt _).symm)).pow n
  rw [tilt_pow,mul_div_cancel₀ _ hn.ne'] at ht
  exact ht.change hi hA ((half_tilt _).trans (cos_angle hA))

end QGCT.Ensemble
