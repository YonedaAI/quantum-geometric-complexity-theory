module

public import QGCT.Torsion.Group

/-!
# At zero the only motions are sixth-root monomial matrices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

namespace QGCT.Torsion

def zero : GL₂ := R (t := 0) (by norm_num)

theorem swap : zero.val = !![0,1;1,0] := by
  change reflect 0 = _
  simp [reflect]

def shape (i j : ℕ) (b : Bool) : Spin := if b then
  !![0,phase ^ i;phase ^ j,0] else !![phase ^ i,0;0,phase ^ j]

theorem tick_shape (i j : ℕ) (b : Bool) :
    U.val * shape i j b = shape i (j+1) b := by
  change tick * _ = _
  cases b <;> simp [tick,shape,pow_succ']

theorem swap_shape (i j : ℕ) (b : Bool) :
    zero.val * shape i j b = shape j i (!b) := by
  cases b <;> simp [swap,shape]

def Known (A : GL₂) := ∃ i j b, A.val = shape i j b

theorem known_one : Known 1 := ⟨0,0,false,by simp [shape,one_fin_two]⟩

theorem known_step (X : GL₂) (hx : X ∈ ({U,zero} : Set GL₂)) (Y : GL₂)
    (hy : Known Y) : Known (X*Y) := by
  obtain ⟨i,j,b,he⟩ := hy
  rcases hx with rfl|hx
  · exact ⟨i,j+1,b,by rw [Units.val_mul,he,tick_shape]⟩
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact ⟨j,i,!b,by rw [Units.val_mul,he,swap_shape]⟩

theorem known_power (X : GL₂) (hx : X ∈ ({U,zero} : Set GL₂)) (Y : GL₂)
    (hy : Known Y) (n : ℕ) : Known (X^n*Y) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact known_step X hx _ ih

theorem known (A : GL₂) (h : A ∈ group U zero) : Known A := by
  unfold group at h
  induction h using Subgroup.closure_induction_left with
  | one => exact known_one
  | mul_left X hx Y _ ih => exact known_step X hx Y ih
  | inv_mul_cancel X hx Y _ ih =>
    have hh : X ^ 6 = 1 := by
      rcases hx with rfl|h
      · exact U_six
      obtain rfl := Set.mem_singleton_iff.mp h
      exact R_six _
    have he : X ^ 5 = X⁻¹ := by rw [← mul_eq_one_iff_eq_inv,← pow_succ,hh]
    rw [← he]
    exact known_power X hx Y ih _

abbrev Code := Fin 6 × Fin 6 × Bool

def decode (c : Code) := shape c.1.val c.2.1.val c.2.2

theorem coded (A : group U zero) : ∃ c : Code, A.val.val = decode c := by
  obtain ⟨i,j,b,he⟩ := known A.val A.property
  refine ⟨(⟨i%6,Nat.mod_lt _ (by decide)⟩,⟨j%6,Nat.mod_lt _ (by decide)⟩,b),?_⟩
  have hp (a : ℕ) : phase ^ (a % 6) = phase ^ a := by
    simpa [IsPrimitiveRoot.iff_orderOf.mp primitive] using pow_mod_orderOf phase a
  simp only [he,decode,shape,hp]

theorem unique : Function.Injective decode := by
  have hn : phase ≠ 0 := primitive.ne_zero (by decide)
  have he (i j : Fin 6) (h : phase ^ i.val = phase ^ j.val) : i = j :=
    Fin.ext (primitive.pow_inj i.isLt j.isLt h)
  rintro ⟨i,j,b⟩ ⟨k,l,c⟩ h
  have h₀ := congrArg (fun A : Spin => A 0 0) h
  have h₁ := congrArg (fun A : Spin => A 0 1) h
  have h₂ := congrArg (fun A : Spin => A 1 0) h
  have h₃ := congrArg (fun A : Spin => A 1 1) h
  cases b <;> cases c <;> simp [decode,shape] at h₀ h₁ h₂ h₃ ⊢
  · exact ⟨he _ _ h₀,he _ _ h₃⟩
  · exact (hn h₀.1).elim
  · exact (hn h₁.1).elim
  exact ⟨he _ _ h₁,he _ _ h₂⟩

end QGCT.Torsion
