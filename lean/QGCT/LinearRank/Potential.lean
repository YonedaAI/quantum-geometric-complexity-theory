module

public import QGCT.LinearRank.Stationary

/-!
# The background potential

A minimum exists because a truth-table space is finite. A minimizing
background leaves a stationary rank after contraction. When one bit is
added to the domain, a uniform table is a multiplexer of two uniform
tables. At the terminal level a target is the XOR of a uniform table
with its translate.
-/

@[expose] public section

noncomputable section

namespace QGCT.LinearRank.Rank

open scoped Classical BigOperators
open Cslib Finset
open QGCT.Coverage (up coord plus)

section Minimum

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (p : Rank (Table Ω))

def objective (S : Tables Ω) := p.value S + 7410 * (p.contract S).mean

theorem mean_nonneg : 0 ≤ p.mean := Finset.expect_nonneg fun _ _ => p.nonneg _

theorem after_contract (Z S : Tables Ω) :
    (p.contract Z).after S = (p.contract (S ∪ Z)).mean := by
  apply Finset.expect_congr rfl
  intro f _
  simp only [gain, contract_value, Set.union_assoc]
  ring

theorem exists_stationary (Z : Tables Ω) :
    ∃ S, p.objective S ≤ p.objective Z ∧ (p.contract S).Stationary := by
  obtain ⟨S, _, h⟩ := Finset.exists_min_image univ p.objective univ_nonempty
  refine ⟨S, h Z (mem_univ _), ?_⟩
  intro D
  have ht := h (D ∪ S) (mem_univ _)
  rw [objective, objective, ← p.after_contract] at ht
  rw [contract_value, gain]
  linarith

end Minimum

section Tables

variable {n : ℕ} {b : ℝ} {p : Rank (BooleanFunction (n+1))}

theorem mux_upper (g : GateBound p b) (h : p.value {coord 0} = 0)
    (f t : BooleanFunction n) :
    p.value {Coverage.join f t} ≤ p.value {up f} + p.value {up t} + 4 * b := by
  have hm := p.value_le_of_gain_le (g.mux_le (show coord 0 ∈ ({coord 0} : Pool (n+1)) from rfl)
    (up f) (up t))
  rw [h, zero_add] at hm
  exact hm.trans (add_le_add_left (add_le_add (p.gain_le _ _) (p.gain_le _ _)) _)

theorem mean_succ (g : GateBound p b) (h : p.value {coord 0} = 0) :
    p.mean ≤ 2 * (p.pull up).mean + 4 * b := by
  have he := Fintype.expect_equiv (Coverage.splitEquiv n)
    (fun ft => p.value {Coverage.join ft.1 ft.2}) (fun f => p.value {f}) (fun _ => rfl)
  rw [← univ_product_univ, Finset.expect_product] at he
  rw [mean, ← he]
  have hu := Finset.expect_le_expect (s := univ)
    (fun f _ => Finset.expect_le_expect (s := univ) (fun t _ => mux_upper g h f t))
  apply hu.trans
  simp only [mean, pull_value, Set.image_singleton, Finset.expect_add_distrib, Fintype.expect_const]
  linarith

theorem contract_pull_mean (p : Rank (BooleanFunction (n+1))) (Z : Pool n) :
    ((p.contract (up '' Z)).pull up).mean = ((p.pull up).contract Z).mean := by
  simp only [mean, contract_value, pull_value, gain, Set.image_union]

/-- Increase of the potential at a stationary background. -/
theorem objective_succ_slack {τ : ℝ} (g : GateBound p b) (i : p.LocalIngleton τ)
    (h : p.value {coord 0} = 0)
    {Z : Pool n} (hs : ((p.pull up).contract Z).Stationary) :
    p.objective (up '' Z) ≤ (p.pull up).objective Z + 39258180 * b + 978120 * τ := by
  have hm := hs.mean_le_slack ((g.pull (fun x : BitString (n+1) => Fin.tail x)).contract Z)
    (i.pull (fun x : BitString (n+1) => Fin.tail x) Z)
  have hz : (p.contract (up '' Z)).value {coord 0} = 0 :=
    le_antisymm ((p.gain_le _ _).trans h.le) (p.gain_nonneg _ _)
  have hu := mean_succ (g.contract (up '' Z)) hz
  rw [contract_pull_mean] at hu
  rw [objective, objective, pull_value]
  linarith

theorem objective_succ (g : GateBound p b) (i : p.Ingleton) (h : p.value {coord 0} = 0)
    {Z : Pool n} (hs : ((p.pull up).contract Z).Stationary) :
    p.objective (up '' Z) ≤ (p.pull up).objective Z + 39258180 * b := by
  simpa only [mul_zero, add_zero] using objective_succ_slack g i.approx.local_test h hs

end Tables

section Terminal

variable {n : ℕ} {b : ℝ} {p : Rank (BooleanFunction n)}

theorem target_upper (g : GateBound p b) (f : BooleanFunction n) :
    p.value {f} ≤ 2 * p.mean + 4 * b := by
  have ht (t : BooleanFunction n) :
      p.value {f} ≤ p.value {t} + p.value {plus t f} + 4 * b := by
    have h₀ := g.xor_le (show t ∈ ({t} : Pool n) ∪ {plus t f} from Or.inl rfl)
      (show plus t f ∈ _ from Or.inr rfl)
    have he : xor t (plus t f) = f := by funext x; simp [xor, plus]
    rw [he] at h₀
    exact (p.value_le_of_gain_le h₀).trans (add_le_add_left (p.subadd _ _) _)
  have hu := Finset.expect_le_expect (s := univ) (fun t _ => ht t)
  rw [Fintype.expect_const, Finset.expect_add_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, Coverage.shift_avg f (fun t => p.value {t})] at hu
  unfold mean
  linarith

theorem target_objective (g : GateBound p b) (f : BooleanFunction n) (S : Pool n) :
    p.value {f} ≤ p.objective S + 4 * b := by
  have ht := p.value_le_of_gain_le (show p.gain {f} S ≤ _ from target_upper (g.contract S) f)
  rw [objective]
  linarith [(p.contract S).mean_nonneg]

end Terminal

end QGCT.LinearRank.Rank
