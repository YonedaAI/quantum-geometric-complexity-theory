module

public import QGCT.Prefix.Factor

/-!
# Divergence of the Hilbert budget, with sharp fixed noise tolerance
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Prefix

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Complexity.UniformDiagonalization
open QGCT.Routing QGCT.Cycles.Switching QGCT.Return
variable (D : Description) (c m : ℕ)

open Filter Factorization

def HighEnergy (ε : ℝ) := ∀ B : ℝ, ∀ᶠ n in atTop, ∀ A : Panel n,
  Accurate ε (grid D n n ℝ) A → ¬Budget A B

variable {ε : ℝ}

theorem finite_energy (h : D.language ∈ P encBits) :
    ∃ B, ∀ n : ℕ, Budget (grid D n n ℝ) B := by
  have ha : (Set.range (cutoff D)).Finite := by
    by_contra hn
    exact ((infinite D).mp hn) h
  refine ⟨(ha.toFinset.card:ℝ)+1,fun n => grid_budget D n n ?_⟩
  refine lt_of_le_of_lt (card_le_card ?_) Nat.lt_two_pow_self
  intro i hi
  obtain ⟨⟨j,_,hj⟩,_⟩ := (mem_seen D n n).mp hi
  exact ha.mem_toFinset.mpr ⟨j,hj⟩

theorem upper_error (h : HighEnergy D ε) : ε < 1/2 := by
  by_contra! he
  obtain ⟨n,hn⟩ := (h 1).exists
  apply hn _ (flat_accurate D he n)
  let e : EuclideanSpace ℝ Unit := EuclideanSpace.single () 1
  refine ⟨Unit,inferInstance,fun _ => (1/2:ℝ) • e, fun _ => e,?_,?_,?_⟩
  · intro i j
    change inner ℝ ((1/2:ℝ) • e) e = (1/2:ℝ)*1
    simp [real_inner_smul_left,e]
  · intro i
    norm_num [norm_smul,e]
  intro j
  simp [e]

theorem high (h : D.language ∉ P encBits) (he : ε < 1/2) : HighEnergy D ε := by
  obtain ⟨d,hd⟩ := parameters he
  intro B
  obtain ⟨k,hk⟩ := exists_nat_gt (8*B/(1/2-ε))
  have hF := (unbounded_counts D).mpr h
  filter_upwards [hF.eventually (eventually_ge_atTop (radix d ^ k))] with n hn A ha hb
  exact ((div_lt_iff₀ (by linarith : (0:ℝ) < 1/2-ε)).mp hk).not_ge
    (grid_obstruction D n n ha hb hd hn)

theorem energy_iff (e : 0 ≤ ε) :
    HighEnergy D ε ↔ D.language ∉ P encBits ∧ ε < 1/2 := by
  constructor
  · intro h
    refine ⟨fun he => ?_,upper_error D h⟩
    obtain ⟨B,hB⟩ := finite_energy D he
    obtain ⟨n,hn⟩ := (h B).exists
    exact hn _ (exact_accurate e _) (hB n)
  exact fun h => high D h.1 h.2

theorem hilbert_sat (e : 0 ≤ ε) :
    HighEnergy sat ε ↔ YonedaAI.UniformGoal ∧ ε < 1/2 := by
  rw [energy_iff _ e,uniform_sat]
end QGCT.Prefix
