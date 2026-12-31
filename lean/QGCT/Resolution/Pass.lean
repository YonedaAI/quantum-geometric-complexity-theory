module

public import QGCT.Resolution.Kernel

/-!
# A phase-selective average of alternating words
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate InnerProductSpace
open Module Finset
open QGCT.Rotor

namespace QGCT.Resolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

def turn : ℕ → List Bool
  | 0 => []
  | n+1 => false::true::turn n

theorem length (n : ℕ) : (turn n).length = 2*n := by
  induction n <;> simp_all [turn]
  omega

variable (A : Experiment E) (z : Circle) (K : ℕ)

def path : List Bool → E →ₗ[ℂ] E
  | [] => LinearMap.id
  | b::w => (A.op b).toLinearMap.comp (path w)

theorem path_apply (w : List Bool) (v : E) : path A w v = run A v w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change A.op b (path A w v) = _
    rw [ih,run]

def blend (z : Circle) (K : ℕ) (v : ℕ → E) :=
  (K:ℂ)⁻¹ • ∑ n ∈ range K, weight z n • v n

theorem linear (f : E →ₗ[ℂ] F) (v : ℕ → E) :
    f (blend z K v) = blend z K (fun n => f (v n)) := by
  simp only [blend,map_smul,map_sum]

def select (v : E) := blend z K (fun n => run A v (turn n))

def cascade (v : E) : ℕ → E
  | 0 => v
  | m+1 => select A z K (cascade v m)

theorem phase_word {u : E} {t : Circle} (hu : motion A u = (t:ℂ) • u) (x : E) (n : ℕ) :
    ⟪u,run A x (turn n)⟫_ℂ = (t:ℂ)^n * ⟪u,x⟫_ℂ := by
  induction n with
  | zero => simp [turn,run]
  | succ n ih => rw [turn,run,run,record_second hu,ih,pow_succ',mul_assoc]

theorem read {u : E} {t : Circle} (hu : motion A u = (t:ℂ) • u) (x : E) :
    ⟪u,select A z K x⟫_ℂ = response z t K * ⟪u,x⟫_ℂ := by
  rw [select,blend,inner_smul_right,inner_sum,response,mul_assoc,Finset.sum_mul]
  simp only [inner_smul_right,phase_word A hu,mul_assoc]

theorem passes {u : E} {t : Circle} (hu : motion A u = (t:ℂ) • u) (x : E) (m : ℕ) :
    ⟪u,cascade A z K x m⟫_ℂ = response z t K ^ m * ⟪u,x⟫_ℂ := by
  induction m with
  | zero => simp [cascade]
  | succ m ih => rw [cascade,read A z K hu,ih,pow_succ',mul_assoc]

end QGCT.Resolution
