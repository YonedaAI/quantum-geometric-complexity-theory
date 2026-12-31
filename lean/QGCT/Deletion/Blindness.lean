module

public import QGCT.Deletion.Patterns

/-!
# Uniform sampling almost always misses an almost everywhere incorrect table
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Deletion

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM Prefix

open Filter Topology

theorem pattern_density {k b : ℕ} {B : Bits k → Prop} [DecidablePred B]
    {P : Word → Prop} (h : ∀ x, P x → Windows B x) (hb : Fintype.card {z // B z} = b)
    (n : ℕ) : density P n ≤ (b / (2 : ℝ)^k) ^ (n/k) := by
  let old : Fintype {z // B z} := inferInstance
  let alt : Fintype {z // B z} := @Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _
  have he : @Fintype.card {z // B z} alt = b := by
    rw [show alt = old from Subsingleton.elim _ _]
    exact hb
  rw [←he]
  exact density_bound h n

theorem sparse_sat (n : ℕ) : density (· ∈ sat.language) n ≤ (7/8:ℝ)^(n/3) := by
  convert pattern_density excludes3 three n using 2
  norm_num

theorem sparse_checks (n : ℕ) :
    density (Detects Set.univ) n ≤ (31/32:ℝ)^(n/6) := by
  convert pattern_density (fun x hx => excludes6 x ((constant_detects x).mp hx).1) six n using 2
  norm_num

theorem sparse_accuracy (n : ℕ) :
    density (Right Set.univ) n ≤ (7/8:ℝ)^(n/3) :=
  (density_mono (fun _ h => h.mp (Set.mem_univ _)) _).trans (sparse_sat n)

theorem rare (k : ℕ) (hk : k ≠ 0) (p : ℝ) (hp : 0 ≤ p) (hq : p < 1)
    {P : Word → Prop} (h : ∀ n, density P n ≤ p^(n/k)) :
    Tendsto (density P) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hp hq).comp (Nat.tendsto_div_const_atTop hk))
    (density_nonneg _) h

theorem blindness :
    Tendsto (density (Detects Set.univ)) atTop (𝓝 0) ∧
    Tendsto (density (fun x => ¬Right Set.univ x)) atTop (𝓝 1) := by
  refine ⟨rare 6 (by decide) (31/32) (by norm_num) (by norm_num) sparse_checks,?_⟩
  have ht := rare 3 (by decide) (7/8) (by norm_num) (by norm_num) sparse_accuracy
  have he := (tendsto_const_nhds (x:=(1:ℝ))).sub ht
  simpa only [sub_zero,←density_compl] using he
end QGCT.Deletion
