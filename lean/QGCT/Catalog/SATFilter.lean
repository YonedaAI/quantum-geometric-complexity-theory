module

public import QGCT.Catalog.SATStair

/-!
# Time–space filtering separates exactly from the machine-index test

Row c may use one of the original c clocked languages. On each
tested length n its local product budget is c·(ρ(n)+1). Since the
underlying candidate agrees with SAT on the entire inspected prefix,
the resource charge depends only on the SAT slices there.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open Uniform.Search (base)
open Finset

variable {c n : ℕ} {L A : Set (List Bool)}

theorem Cheap.congr (H : Cheap L m b)
    (he : ∀ x : List Bool, x.length = m → (x ∈ L ↔ x ∈ A)) : Cheap A m b := by
  obtain ⟨k,Q,hQ,M,T,S,hM,hb⟩ := H
  refine ⟨k,Q,hQ,M,T,S,?_,hb⟩
  intro x hx
  simpa only [_root_.Turing.MultiTapeTM.indicator,he x hx] using hM x hx

theorem price_eq_of_agree (he : ∀ x : List Bool, x.length = m → (x ∈ L ↔ x ∈ A)) :
    price L m = price A m := by
  apply le_antisymm
  · exact price_le.mpr ((price_le.mp (le_refl _)).congr (fun x hx => (he x hx).symm))
  exact price_le.mpr ((price_le.mp (le_refl _)).congr he)

variable (ρ : ℕ → ℕ)

def Pass (c m : ℕ) :=
  ∃ i : Fin c, Matches sat m i.val ∧
    ∀ n ≤ m, Cheap (base i.val) n (c*(ρ n+1))

def Funded (c m : ℕ) :=
  ∀ n ≤ m, price sat.language n ≤ c*(ρ n+1)

theorem pass_iff : Pass ρ c m ↔ Fits sat c m ∧ Funded ρ c m := by
  constructor
  · rintro ⟨i,hi,hb⟩
    exact ⟨⟨i,hi⟩,fun n hn => price_le.mpr
      ((hb n hn).congr (fun x hx => hi x (hx.le.trans hn)))⟩
  rintro ⟨⟨i,hi⟩,hb⟩
  exact ⟨i,hi,fun n hn => (price_le.mp (hb n hn)).congr
    (fun x hx => (hi x (hx.le.trans hn)).symm)⟩

theorem fundable (m : ℕ) : ∃ c, Funded ρ c m := by
  refine ⟨(range (m+1)).sup (price sat.language),fun n hn => ?_⟩
  exact (le_sup (f := price sat.language) (mem_range.mpr (Nat.lt_succ_of_le hn))).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

def reserve (m : ℕ) := Nat.find (fundable ρ m)

theorem reserve_le : reserve ρ m ≤ c ↔ Funded ρ c m := by
  constructor
  · intro h n hn
    exact (Nat.find_spec (fundable ρ m) n hn).trans (Nat.mul_le_mul_right _ h)
  exact Nat.find_min' (fundable ρ m)

def threshold (m : ℕ) := max (cutoff sat m) (reserve ρ m)

theorem threshold_le : threshold ρ m ≤ c ↔ Pass ρ c m := by
  rw [threshold,max_le_iff,cutoff_le,reserve_le,pass_iff]

theorem threshold_mono : Monotone (threshold ρ) := by
  intro a z haz
  rw [threshold_le,pass_iff]
  obtain ⟨hf,hb⟩ := (pass_iff ρ).mp ((threshold_le ρ).mp (le_refl (threshold ρ z)))
  exact ⟨fewer _ _ z hf haz,fun n hn => hb n (hn.trans haz)⟩

theorem row_empty (hc : 32*(c*(ρ m+1)) < (m-219)^2) : ¬ Pass ρ c m := by
  intro h
  have hh := (pass_iff ρ).mp h
  exact hc.not_ge ((sat_window m).1.trans (Nat.mul_le_mul_left _ (hh.2 m le_rfl)))

end QGCT.Catalog.Split
