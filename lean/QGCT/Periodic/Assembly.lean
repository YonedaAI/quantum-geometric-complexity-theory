module

public import QGCT.Periodic.Components

/-!
# Assembly of finite characters with prescribed return time

We keep an integral value for every degree. Degree zero records the
dimension and the other degrees include exactly the window being tested.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Periodic


open Finset Matrix

def Realizes (n : ℕ) (t : ℕ → ℤ) : Prop :=
  ∃ r : ℕ, ∃ z : Fin r → ℂ, (∀ i, z i ^ n = 1) ∧ ∀ d : ℕ, (∑ i, z i ^ d) = (t d : ℂ)

variable {n q : ℕ} {t u : ℕ → ℤ}

theorem Realizes.of_sum {W : Type*} [Fintype W] {z : W → ℂ}
    (hz : ∀ i, z i ^ n = 1) (he : ∀ d : ℕ, (∑ i, z i ^ d) = (t d : ℂ)) :
    Realizes n t := by
  let e := (Fintype.equivFin W).symm
  exact ⟨_,fun i => z (e i),fun i => hz _,fun d =>
    (Equiv.sum_comp e (fun i => z i ^ d)).trans (he d)⟩

theorem Realizes.cycle (hq : 0 < q) (hd : q ∣ n) : Realizes n (block q) := by
  refine Realizes.of_sum (z := fun i : Polynomial.nthRootsFinset q (1 : ℂ) => i.val)
    (fun i => ?_) fun d => ?_
  · obtain ⟨k,rfl⟩ := hd
    rw [pow_mul,(Polynomial.mem_nthRootsFinset hq _).mp i.property,one_pow]
  · rw [sum_coe_sort _ (fun z : ℂ => z ^ d)]
    exact cycle_sum hq d

theorem Realizes.component (hq : 0 < q) (hd : q ∣ n) : Realizes n (primitive q) := by
  refine Realizes.of_sum (z := fun i : primitiveRoots q ℂ => i.val)
    (fun i => ?_) fun d => ?_
  · exact ((isPrimitiveRoot_of_mem_primitiveRoots i.property).pow_eq_one_iff_dvd _).mpr hd
  · rw [sum_coe_sort _ (fun z : ℂ => z ^ d)]
    exact primitive_sum hq d

theorem Realizes.add (ht : Realizes n t) (hu : Realizes n u) :
    Realizes n (fun d => t d + u d) := by
  obtain ⟨r,z,hz,he⟩ := ht
  obtain ⟨s,w,hw,hf⟩ := hu
  refine Realizes.of_sum (z := Sum.elim z w) (fun i => ?_) fun d => ?_
  · cases i with
    | inl i => exact hz i
    | inr i => exact hw i
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr,he,hf,Int.cast_add]

theorem Realizes.copies (ht : Realizes n t) (k : ℕ) :
    Realizes n (fun d => (k : ℤ) * t d) := by
  obtain ⟨r,z,hz,he⟩ := ht
  refine Realizes.of_sum (z := fun i : Fin k × Fin r => z i.2) (fun i => hz _) fun d => ?_
  rw [Fintype.sum_prod_type]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]

theorem Realizes.sum {I : Type*} [Fintype I] {t : I → ℕ → ℤ}
    (ht : ∀ i, Realizes n (t i)) : Realizes n (fun d => ∑ i, t i d) := by
  unfold Realizes at ht
  choose r z hz he using ht
  refine Realizes.of_sum (z := fun i : Σ j, Fin (r j) => z i.1 i.2)
    (fun i => hz _ _) fun d => ?_
  rw [Fintype.sum_sigma]
  simp only [he,Int.cast_sum]

theorem Realizes.matrix (ht : Realizes n t) (hn : 0 < n) :
    ∃ r : ℕ, ∃ U : GL (Fin r) ℂ, (r : ℤ) = t 0 ∧ U ^ n = 1 ∧
      ∀ d : ℕ, (U ^ d).val.trace = (t d : ℂ) := by
  obtain ⟨r,z,hz,he⟩ := ht
  have ha : diagonal z ^ n = 1 := by
    rw [diagonal_pow,show z ^ n = 1 from funext hz]
    exact diagonal_one
  let U : GL (Fin r) ℂ :=
    ⟨diagonal z,diagonal z ^ (n-1),
      by rw [← pow_succ',Nat.sub_add_cancel hn,ha],
      by rw [← pow_succ,Nat.sub_add_cancel hn,ha]⟩
  refine ⟨r,U,?_,?_,?_⟩
  · apply Int.cast_injective (α := ℂ)
    simpa using he 0
  · apply Units.ext
    rw [Units.val_pow_eq_pow_val]
    exact ha
  · intro d
    rw [Units.val_pow_eq_pow_val]
    change (diagonal z ^ d).trace = _
    rw [diagonal_pow,trace_diagonal]
    exact he d

end QGCT.Periodic
