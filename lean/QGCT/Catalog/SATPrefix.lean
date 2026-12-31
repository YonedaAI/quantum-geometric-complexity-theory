module

public import QGCT.Catalog.SATScreen
public import CslibFrontier.Computability.Complexity.Classes.P.Closure

/-!
# The complete prefix test with one-sided candidate selection

For each negative input through the inspected length a different
clocked polynomial-time candidate can supply a rejection. The only
consistency condition is that the selected candidate accepts all SAT
yes instances through that length. The product charge is imposed on
the exact length being inspected.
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

open Uniform.Search (base)

variable {c : ℕ}

def Protects (i m : ℕ) :=
  ∀ y : List Bool, y.length ≤ m → y ∈ sat.language → y ∈ base i

def Covers (c m b : ℕ) :=
  ∀ x : List Bool, x.length ≤ m → x ∉ sat.language →
    ∃ i : Fin (2^c), Protects i.val m ∧ x ∉ base i.val ∧ Cheap (base i.val) m b

theorem Covers.bound (H : Covers c m b) :
    (m-219-16*c)^2 ≤ 32*b := by
  by_contra! hn
  obtain ⟨x,hx,hn,h₁⟩ := hard_negative (fun i : Fin (2^c) => base i.val)
    (Fintype.card_fin _).le hn
  obtain ⟨i,hi,hx',hb⟩ := H x hx.le hn
  exact h₁ i ⟨hb,fun y hy => hi y hy.le,hx'⟩

theorem Covers.single {i : Fin (2^c)} (h : Matches sat m i.val)
    (hb : Cheap (base i.val) m b) : Covers c m b := by
  intro x hx hn
  exact ⟨i,fun y hy => (h y hy).mpr,mt (h x hx).mp hn,hb⟩

theorem price_poly {L : Set (List Bool)} (h : L ∈ P encBits) :
    ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ m, Cheap L m (f m) := by
  obtain ⟨t,s,ht,hs,k,Q,hQ,M,hM⟩ :=
    mem_P_iff_exists_decidableInTimeAndSpace.mp h
  refine ⟨fun m => (Nat.size (3 * (Nat.card Q + 1)) + (3*k+2)*(s m+1)) * t m,?_,?_⟩
  · fun_prop
  intro m
  refine ⟨k,Q,hQ,M,t m,s m,?_,?_⟩
  · intro x hx
    rw [← hx]
    exact hM x
  exact Nat.mul_le_mul_right _ ((snapshotBitBudget_mono _ _ (min_le_left _ _)).trans
    (snapshotBitBudget_le _ _ _))

theorem covers_of_poly (h : sat.language ∈ P encBits) :
    ∃ c, ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧ ∀ m, Covers c m (f m) := by
  obtain ⟨i,hi⟩ := Uniform.Search.exhaustive h
  obtain ⟨f,hf,hc⟩ := price_poly (Uniform.Search.base_poly i)
  refine ⟨i,f,hf,fun m => Covers.single (i := ⟨i,Nat.lt_two_pow_self⟩) ?_ (hc m)⟩
  exact (Prefix.fixed_index sat i).mpr hi m

end QGCT.Catalog.Split
