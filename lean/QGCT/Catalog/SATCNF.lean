module

public import QGCT.Catalog.SATMachine

/-!
# Direct comparison on valid encodings with the CSLib product bound

The same graded cut argument works under the usual CNF decision
hypothesis. Every word used by the lower bound is a valid encoding
of a formula with one literal per clause.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

variable [Finite Q] {t s : ℕ → ℕ}

def formula (p : ℕ) (i j : Name d) :=
  atom (number i) true ++ pad p ++ atom (number j) false

theorem formula_code (p : ℕ) (i j : Name d) :
    encCNF (formula p i j) = sample p i j := by
  rw [formula,concat,concat]
  rfl

theorem formula_units (p : ℕ) (i j : Name d) :
    ∀ c ∈ formula p i j, List.length c = 1 := by
  intro c hc
  simp only [formula,atom,pad,List.mem_append,List.mem_singleton,List.mem_replicate] at hc
  rcases hc with (rfl|⟨_,rfl⟩)|rfl <;> rfl

theorem formula_sat (p : ℕ) (i j : Name d) :
    formula p i j ∈ SAT ↔ i ≠ j := by
  have he := sample_sat p i j
  rw [sat_language] at he
  change cnfDecoder.decode (sample p i j) ∈ SAT ↔ i ≠ j at he
  rw [← formula_code,cnfDecoder.decode_enc] at he
  exact he

theorem unit_time_space
    (H : ∀ φ : CNF ℕ, (∀ c ∈ φ, List.length c = 1) →
      M.ComputesInTimeAndSpace (encCNF φ) [MultiTapeTM.indicator SAT φ]
        (t (encCNF φ).length) (s (encCNF φ).length)) (m : ℕ) :
    (m-219)^2 ≤ 32 * (t m * snapshotBitBudget k Q (min (s m) (k*(t m+1)))) := by
  by_cases hm : 203 ≤ m
  · obtain ⟨d,p,he,_,hd⟩ := exact_length hm
    have run (i j : Name d) : M.ComputesInTimeAndSpace (sample p i j)
        [decide (i ≠ j)] (t m) (s m) := by
      simpa [formula_code,MultiTapeTM.indicator,formula_sat,he] using
        H (formula p i j) (formula_units p i j)
    have hr : Rejects M p (t m) (s m) (univ : Finset (Name d)) := by
      constructor
      · intro i _
        simpa using run i i
      intro i _ j _ hi _
      by_contra hn
      have := (run i j).1.unique hi
      simp [hn] at this
    rw [Nat.mul_comm (t m)]
    exact (Nat.pow_le_pow_left (by omega : m-219 ≤ 16*(d-1)) 2).trans
      (hr.square (h := d) (by simp [Name]))
  simp [Nat.sub_eq_zero_of_le (by omega : m ≤ 219)]

theorem cnf_time_space
    (H : ∀ φ : CNF ℕ, M.ComputesInTimeAndSpace (encCNF φ) [MultiTapeTM.indicator SAT φ]
      (t (encCNF φ).length) (s (encCNF φ).length)) (m : ℕ) :
    (m-219)^2 ≤ 32 * (t m * snapshotBitBudget k Q (min (s m) (k*(t m+1)))) :=
  unit_time_space (M := M) (fun φ _ => H φ) m

theorem cnf_factor_33
    (H : ∀ φ : CNF ℕ, M.ComputesInTimeAndSpace (encCNF φ) [MultiTapeTM.indicator SAT φ]
      (t (encCNF φ).length) (s (encCNF φ).length)) (hm : 14454 ≤ m) :
    m^2 ≤ 33 * (t m * snapshotBitBudget k Q (min (s m) (k*(t m+1)))) := by
  have hz := cnf_time_space H m
  have he : 65*m ≤ 66*(m-219) := by omega
  have hu := Nat.pow_le_pow_left he 2
  rw [mul_pow,mul_pow] at hu
  omega

end QGCT.Catalog.Split
