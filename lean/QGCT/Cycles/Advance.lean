module

public import QGCT.Cycles.PhaseCycle

/-!
# Construct a phase certificate from an advancing map and an invariant coordinate
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

variable {α I J L : Type*} {p t : ℕ}

/-- A phase together with an invariant coordinate distinguishes the rows.
Consequently the advancing map returns every row after p steps. -/
theorem return_after (p : ℕ) (f : I → I) (u : I → ℕ) (z : I → L)
    (hu : ∀ i, u i<p) (hf : ∀ i, u (f i)=(u i+1)%p)
    (hz : ∀ i, z (f i)=z i) (hi : ∀ x y, u x=u y → z x=z y → x=y) :
    ∀ i, f^[p] i=i := by
  intro i
  have he (k : ℕ) : u (f^[k] i) = (u i+k)%p ∧ z (f^[k] i)=z i := by
    induction k with
    | zero => exact ⟨(Nat.mod_eq_of_lt (hu i)).symm,rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply',hf,hz,ih.1,ih.2,Nat.mod_add_mod,Nat.add_assoc]
      exact ⟨rfl,rfl⟩
  exact hi _ _ ((he p).1.trans (by rw [Nat.add_mod_right,Nat.mod_eq_of_lt (hu i)])) (he p).2

/-- Labels read the advancing phase. The matching permutation reverses
the advancing map. -/
def advance {F G : I → J} (p : ℕ) (hp : 0<p) (f : I → I) (height : J → ℕ)
    (hlink : ∀ i, G i=F (f i))
    (hu : ∀ i, height (F i)<p) (hf : ∀ i, height (G i)=(height (F i)+1)%p)
    (hr : ∀ i, f^[p] i=i) : PhaseCycle F G p :=
  let σ : Equiv.Perm I := {
    toFun := f
    invFun := f^[p-1]
    left_inv i := by
      rw [← Function.iterate_succ_apply f, show (p-1).succ=p by omega,hr]
    right_inv i := by
      rw [← Function.iterate_succ_apply' f, show (p-1).succ=p by omega,hr] }
  { move := σ⁻¹
    link i := by
      rw [hlink]
      change F i = F (σ (σ.symm i))
      rw [Equiv.apply_symm_apply]
    height := height
    step i := by
      refine ⟨hu i,hf i,?_⟩
      have he : σ^p=1 := by
        ext i
        rw [Equiv.Perm.coe_pow]
        exact hr i
      rw [inv_pow,he,inv_one];rfl }

def phaseOfRows {F G : I → J} (p : ℕ) (hp : 0<p) (f : I → I) (height : J → ℕ)
    (u : I → ℕ) (z : I → L) (hlink : ∀ i, G i=F (f i))
    (hh : ∀ i, height (F i)=u i)
    (hu : ∀ i, u i<p) (hf : ∀ i, u (f i)=(u i+1)%p)
    (hz : ∀ i, z (f i)=z i) (hi : ∀ x y, u x=u y → z x=z y → x=y) :
    PhaseCycle F G p :=
  advance p hp f height hlink (fun i => by rw [hh];exact hu i)
    (fun i => by rw [hlink,hh,hh,hf]) (return_after p f u z hu hf hz hi)


end QGCT.Cycles
