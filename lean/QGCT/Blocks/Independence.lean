module

public import QGCT.Blocks.Local

/-!
# Distinct readings force maximal growth

A blockwise change of basis separates four scalar interpolation
problems on the same nodes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical ComplexConjugate
open Matrix Finset

open QGCT.Torsion Module

namespace QGCT.Blocks

variable {x : ℕ → ℝ} {r : ℕ}

theorem independent (h : ∀ i, |x i| < 1) (f : Fin r → ℕ)
    (hd : Function.Injective (fun j => x (f j))) :
    LinearIndependent ℂ (fun a : Fin 4 × Fin r => coordinate x a.2 a.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g he
  have hv (j : Fin r) : ∀ b : Fin 4, (∑ k : Fin r, g (b,k) * (x (f j) : ℂ) ^ k.val) = 0 := by
    have hv := congrFun he (f j)
    rw [Fintype.sum_prod_type] at hv
    apply (Fintype.linearIndependent_iff.mp (local_independent (f j) (h _)))
      (fun b => ∑ k : Fin r, g (b,k) * (x (f j) : ℂ) ^ k.val)
    simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,evaluate,smul_smul,
      Finset.sum_smul] using hv
  rintro ⟨b,k⟩
  have hg : (fun t : Fin r => g (b,t)) = 0 :=
    eq_zero_of_forall_index_sum_mul_pow_eq_zero
      (f := fun j => (x (f j) : ℂ)) (Complex.ofReal_injective.comp hd) (fun j => hv j b)
  exact congrFun hg k

theorem lower (h : ∀ i, |x i| < 1) (f : Fin r → ℕ)
    (hd : Function.Injective (fun j => x (f j))) {N : ℕ} (hn : N ≤ 4*r) :
    LinearIndependent ℂ (fun i : Fin N => entry x i.val) := by
  let g : Fin N → Fin 4 × Fin r := fun i =>
    (⟨i.val%4,by omega⟩,⟨i.val/4,by omega⟩)
  have hg : Function.Injective g := by
    intro i j hij
    have ha := congrArg (fun p : Fin 4 × Fin r => p.1.val) hij
    have hb := congrArg (fun p : Fin 4 × Fin r => p.2.val) hij
    dsimp [g] at ha hb
    omega
  exact (independent h f hd).comp g hg

theorem initial_eq (h : ∀ i, |x i| < 1) (f : Fin r → ℕ)
    (hd : Function.Injective (fun j => x (f j))) {N : ℕ} (hn : N ≤ 4*r) :
    finrank ℂ (initial x N) = N := by
  rw [initial,finrank_span_eq_card (lower h f hd hn),Fintype.card_fin]

end QGCT.Blocks
