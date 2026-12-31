module

public import QGCT.Contextual.Ceiling
public import QGCT.Submodular.Scale

/-!
# A uniform quantitative separation

One price, chosen before the output truth table, simultaneously beats
every calibrated approximate realization on all but a specified number
of tables. Gate budgets may differ, so the comparison is cross-multiplied.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Balance

namespace QGCT.Contextual

theorem bound_linear (n b : ℕ) : bound n b = (2304+7499012903433216*n)*b := by
  unfold bound residualBound overhead
  ring

theorem bound_gap {n : ℕ} (hn : 144 ≤ n) : 4*bound n 1 < width n := by
  rw [bound_linear, mul_one]
  change 4*(2304+7499012903433216*n)+1 ≤ width n
  rw [width_iff]
  induction n,hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    linarith only [ih,Nat.zero_le d,Nat.zero_le (d^2),Nat.zero_le (d^3)]

theorem normalized_gap {n c : ℕ} (hn : 144 ≤ n) (hc : 0 < c)
    {x y : ℕ} (hx : width n * budget n ≤ 4*x) (hy : y ≤ bound n c) :
    y * budget n < x * c := by
  have he : 4*bound n c < width n * c := by
    have h := Nat.mul_lt_mul_of_pos_right (bound_gap hn) hc
    rw [bound_linear, mul_one] at h
    rw [bound_linear, ← Nat.mul_assoc]
    exact h
  have h₁ := Nat.mul_lt_mul_of_pos_right he (budget_pos n)
  have h₂ := Nat.mul_le_mul_right c hx
  have h₃ := Nat.mul_le_mul_right (budget n) hy
  linarith only [h₁,h₂,h₃]

theorem measurement_separation {n : ℕ} (hn : 144 ≤ n) :
    ∃ (p : SubmodPrice n (budget n)) (bad : Finset (BooleanFunction n)),
      bad.card ≤ n + 2^(2^n / 2) ∧
      ∀ f ∉ bad, ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
          [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
          {δ : ℝ} (L : ProjectiveLift (BooleanFunction n) 𝕜 H δ) {c : ℕ},
        0 < c → δ < 1/2 → L.charge (inputs n) = 0 →
        (∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
          L.charge (insert (applyGate o v) (Set.range v)) ≤ L.charge (Set.range v) + c) →
        L.charge {f} * budget n < p.value {f} * c := by
  obtain ⟨p,hp⟩ := near_sqrt (n := n) (by omega)
  refine ⟨p,_,hp,?_⟩
  intro f hf 𝕜 H h𝕜 hH hIP hFin δ L c hc hd hfree hstep
  have hx : width n * budget n ≤ 4*p.value {f} :=
    le_of_not_gt (fun h => hf (mem_filter.mpr ⟨mem_univ _,h⟩))
  exact normalized_gap hn hc hx (local_ceiling L hd hfree hstep f)

end QGCT.Contextual
