module

public import QGCT.Catalog.SATGrid
public import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# A single fixed machine at every length

The local test allows a new implementation at each length. Here one
machine must realize the entire language. Its time times snapshot bit
budget must be bounded by a constant multiple of the chosen scale plus
a constant. The time and space bounds are for this same machine.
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

def Fixed (L : Set (List Bool)) (ρ : ℕ → ℕ) :=
  ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapeTM k Bool Q)
    (t s : ℕ → ℕ) (C : ℕ), (∀ n, Slice M L n (t n) (s n)) ∧
      ∀ n, costBits k Q (t n) (s n) * t n ≤ C*(ρ n+1)

theorem Fixed.local_bound (H : Fixed L ρ) :
    ∃ C : ℕ, ∀ n, Cheap L n (C*(ρ n+1)) := by
  obtain ⟨k,Q,hQ,M,t,s,C,h,hc⟩ := H
  exact ⟨C,fun n => ⟨k,Q,hQ,M,_,_,h n,hc n⟩⟩

theorem cost_pos (k : ℕ) (Q : Type) (T S : ℕ) : 1 ≤ costBits k Q T S := by
  have hs : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.lt_size.mpr (by simp;omega)
  unfold costBits snapshotBitBudget
  omega

theorem Fixed.time (H : Fixed L ρ) : L ∈ DTIME encBits ρ := by
  obtain ⟨k,Q,hQ,M,t,s,C,h,hc⟩ := H
  refine mem_DTIME_iff_exists_space.mpr ⟨C,C,s,k,Q,hQ,M,?_⟩
  intro x
  have ht := (Nat.le_mul_of_pos_left (t x.length) (cost_pos _ _ _ _)).trans (hc x.length)
  rw [Nat.mul_add,Nat.mul_one] at ht
  exact (h x.length x rfl).mono ht le_rfl

theorem Fixed.change (H : Fixed L ρ) {D : ℕ} (hD : ∀ n, ρ n ≤ D*(σ n+1)) :
    Fixed L σ := by
  obtain ⟨k,Q,hQ,M,t,s,C,h,hc⟩ := H
  refine ⟨k,Q,hQ,M,t,s,C*(D+1),h,fun n => (hc n).trans ?_⟩
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (hD n) (Nat.succ_pos _))

theorem budget (k : ℕ) (Q : Type) (a b : ℕ) :
    ∃ D : ℕ, ∀ u, costBits k Q (a*u+b) (a*u+b) * (a*u+b) ≤ D*(u^2+1) := by
  let K := Nat.size (3*(Nat.card Q+1)) + (3*k+2)
  let A := a+b+1
  refine ⟨K*A^2*2,fun u => ?_⟩
  let q := a*u+b
  have hq : q+1 ≤ A*(u+1) := by unfold q A; nlinarith
  have hb : costBits k Q q q ≤ K*(q+1) := by
    have hu := (snapshotBitBudget_mono k Q (min_le_left q (k*(q+1)))).trans
      (snapshotBitBudget_le k Q q)
    refine hu.trans ?_
    unfold K
    rw [Nat.add_mul (Nat.size (3*(Nat.card Q+1))) (3*k+2)]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
  calc
    _ ≤ K*(q+1)*(q+1) := Nat.mul_le_mul hb (Nat.le_succ q)
    _ = K*(q+1)^2 := by ring
    _ ≤ K*(A*(u+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
    _ = K*A^2*(u+1)^2 := by ring
    _ ≤ K*A^2*(2*(u^2+1)) := Nat.mul_le_mul_left _ (by nlinarith [sq_nonneg (u-1 : ℤ)])
    _ = _ := by ring

theorem of_time (H : L ∈ DTIME encBits ρ) : Fixed L (fun n => ρ n ^ 2) := by
  obtain ⟨a,b,k,Q,hQ,M,hM⟩ := H
  obtain ⟨D,hD⟩ := budget k Q a b
  refine ⟨k,Q,hQ,M,fun n => a*ρ n+b,fun n => a*ρ n+b,D,?_,fun n => hD (ρ n)⟩
  intro n x hx
  subst n
  exact hM x

theorem polynomial :
    L ∈ P encBits ↔ ∃ d : ℕ, Fixed L (· ^ d) := by
  rw [mem_P_iff_exists_mem_DTIME]
  constructor
  · rintro ⟨d,hd⟩
    refine ⟨d*2,?_⟩
    simpa only [pow_mul] using of_time hd
  rintro ⟨d,hd⟩
  exact ⟨d,hd.time⟩

theorem Fixed.required (H : Fixed sat.language ρ) : Quadratic ρ := by
  obtain ⟨C,hc⟩ := H.local_bound
  exact (fund_iff ρ).mp ⟨C,fun _ n _ => price_le.mpr (hc n)⟩

end UniformCost

end QGCT.Catalog.Split
