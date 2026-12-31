module

public import QGCT.Catalog.SATFixedGrid
public import QGCT.Catalog.SATHierarchy

/-!
# Genuine degree gaps for the fixed-machine prefix tables

For any d ≥ 1 the interval from d to 2d+2 contains a strict increase
of the fixed-product classes. There are also strict increases at
arbitrarily high degrees even within one-sided SAT candidates passing
every unit instance and any specified finite exam.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing

namespace UniformCost

variable {L A : Set (List Bool)} {ρ σ : ℕ → ℕ}

open Uniform.Search (base)
open Filter

variable (K : Type*) [Field K]

theorem shift_degree {a b : ℕ} (hab : a ≤ b)
    (h : Fixed L (· ^ a)) : Fixed L (· ^ b) := by
  apply h.change (D := 1)
  intro n
  rw [one_mul]
  rcases n with _|n
  · cases a <;> simp
  exact (Nat.pow_le_pow_right (Nat.succ_pos _) hab).trans (Nat.le_succ _)

theorem crossing (d : ℕ) (h : Diverges K L (· ^ d)) (hp : L ∈ P encBits) :
    ∃ e : ℕ, d < e ∧ Fixed L (· ^ e) ∧
      ∀ j : ℕ, Diverges K L (· ^ j) ↔ j < e := by
  let he := polynomial.mp hp
  let e := Nat.find he
  have ha : Fixed L (· ^ e) := Nat.find_spec he
  have hc (j : ℕ) : Diverges K L (· ^ j) ↔ j < e := by
    rw [degree]
    exact ⟨fun hn => lt_of_not_ge (fun hj => hn (shift_degree hj ha)),
      Nat.find_min he⟩
  exact ⟨e,(hc d).mp h,ha,hc⟩

theorem neighboring (d : ℕ) (hd : 1 ≤ d) :
    ∃ (L : Set (List Bool)) (e : ℕ), d < e ∧ e ≤ 2*(d+1) ∧
      Fixed L (· ^ e) ∧ (∀ j : ℕ, Diverges K L (· ^ j) ↔ j < e) := by
  obtain ⟨A,hu,hl⟩ := Set.exists_of_ssubset
    (DTIME_pow_ssubset_DTIME_pow hd (Nat.lt_succ_self d))
  have hg : Diverges K A (· ^ d) := (degree K _).mpr fun h => hl h.time
  have hf : Fixed A (· ^ (2*(d+1))) := by
    rw [Nat.mul_comm]
    simpa only [pow_mul] using of_time hu
  obtain ⟨e,he,hf',hc⟩ := crossing K d hg (polynomial.mpr ⟨_,hf⟩)
  exact ⟨A,e,he,le_of_not_gt (fun h => (degree K _).mp ((hc _).mpr h) hf),hf',hc⟩

theorem uniform_barrier (d : ℕ) {E : Set (List Bool)} (hE : E.Finite) :
    ∃ (i e : ℕ), d < e ∧ Fixed (base i) (· ^ e) ∧
      (∀ j : ℕ, Diverges K (base i) (· ^ j) ↔ j < e) ∧
      base i ⊆ sat.language ∧ ((sat.language : Set (List Bool)) \ base i).Infinite ∧
      (∀ x : List Bool, Singletons (cnfDecoder.decode x) ∨ x ∈ E →
        (x ∈ base i ↔ x ∈ sat.language)) ∧
      (∀ u p, Table (base i) u p) ∧
      (∀ m, (m-219)^2 ≤ 32*price (base i) m ∧ price (base i) m ≤ Lookup.cap m) := by
  obtain ⟨i,hn,hs,hi,hx,ht⟩ := Tag.hierarchy d hE
  have hd : Diverges K (base i) (· ^ d) := (degree K _).mpr (fun h => hn h.time)
  obtain ⟨e,he,hf,hg⟩ := crossing K d hd (Uniform.Search.base_poly i)
  exact ⟨i,e,he,hf,hg,hs,hi,hx,ht,fun m => ⟨table_floor ht m,ceiling _ _⟩⟩

theorem strict_above (d : ℕ) {E : Set (List Bool)} (hE : E.Finite) :
    ∃ (i e : ℕ), d ≤ e ∧ Diverges K (base i) (· ^ e) ∧
      ¬ Diverges K (base i) (· ^ (e+1)) ∧
      (∀ x : List Bool, Singletons (cnfDecoder.decode x) ∨ x ∈ E →
        (x ∈ base i ↔ x ∈ sat.language)) := by
  obtain ⟨i,e,he,_,hg,_,_,hx,_⟩ := uniform_barrier K d hE
  exact ⟨i,e-1,by omega,(hg _).mpr (by omega),fun h => by
    have := (hg _).mp h
    omega,hx⟩

end UniformCost

end QGCT.Catalog.Split
