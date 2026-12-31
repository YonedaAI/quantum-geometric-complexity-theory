module

public import QGCT.Catalog.SATPrefix

/-!
# The obstruction to unrestricted lifting

For a fixed finite catalog, even unbounded product budgets give
a sound one-sided cover at arbitrarily large inspected lengths only
if the SAT language is in P. Conversely membership in P supplies a
single clocked candidate with a polynomial charge.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Finset
open Uniform.Search (base)

def Safe (i : ℕ) := ∀ x : List Bool, x ∈ sat.language → x ∈ base i

def common (A : Finset ℕ) : Set (List Bool) := {x | ∀ i ∈ A, x ∈ base i}

theorem common_poly (A : Finset ℕ) : common A ∈ P encBits := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => true,by fun_prop,fun x => ?_⟩
    simp [common]
  | @insert i A _ ih =>
    have he : common (insert i A) = base i ∩ common A := by
      ext x
      simp [common]
    rw [he]
    exact inter_mem_P (Uniform.Search.base_poly _) ih

theorem safe_after (i : ℕ) : ∃ m, Protects i m → Safe i := by
  by_cases hs : Safe i
  · exact ⟨0,fun _ => hs⟩
  unfold Safe at hs
  obtain ⟨x,hx⟩ := not_forall.mp hs
  exact ⟨x.length,fun h => (hx (h _ le_rfl)).elim⟩

theorem common_eq {c : ℕ} (h : ∀ n, ∃ m b, n ≤ m ∧ Covers c m b) :
    (sat.language : Set (List Bool)) = common ((range (2^c)).filter Safe) := by
  ext x
  constructor
  · intro hx i hi
    exact (mem_filter.mp hi).2 x hx
  intro hx
  by_contra hn
  choose u hu using safe_after
  obtain ⟨m,b,hm,hc⟩ := h (max x.length ((range (2^c)).sup u))
  obtain ⟨i,hi,hi',_⟩ := hc x ((le_max_left _ _).trans hm) hn
  have hr := mem_range.mpr i.isLt
  have hs : Safe i.val := hu _ (fun y hy =>
    hi y (hy.trans ((le_sup (f := u) hr).trans ((le_max_right _ _).trans hm))))
  exact hi' (hx _ (mem_filter.mpr ⟨hr,hs⟩))

theorem cofinal_iff :
    (∃ c, ∀ n, ∃ m b, n ≤ m ∧ Covers c m b) ↔ sat.language ∈ P encBits := by
  constructor
  · rintro ⟨c,hc⟩
    exact (common_eq hc).symm ▸ common_poly _
  intro h
  obtain ⟨c,f,_,hf⟩ := covers_of_poly h
  exact ⟨c,fun n => ⟨n,f n,le_rfl,hf n⟩⟩

theorem polynomial_iff :
    (∃ c, ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ m, Covers c m (f m)) ↔
      sat.language ∈ P encBits := by
  refine ⟨?_,covers_of_poly⟩
  rintro ⟨c,f,_,hf⟩
  exact cofinal_iff.mp ⟨c,fun n => ⟨n,f n,le_rfl,hf n⟩⟩

theorem unrestricted :
    YonedaAI.UniformGoal ↔ ∀ c, ∃ n, ∀ m ≥ n, ∀ b, ¬ Covers c m b := by
  rw [uniform_sat,← cofinal_iff]
  simp only [not_exists,not_forall,not_and]
  exact forall_congr' fun _ => exists_congr fun _ =>
    forall_congr' fun _ => ⟨fun h hn b => h b hn,fun h b hn => h hn b⟩

end QGCT.Catalog.Split
