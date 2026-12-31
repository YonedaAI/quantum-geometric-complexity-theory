module

public import QGCT.Catalog.SATWitnessShort

/-!
# The per-cut mixture law for each fixed witness

Conditioning on the random table gives a disjoint rectangular
partition of the short accepting set. Averaging recovers the original
probability of that event under ordinary online coin flips.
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

namespace Witness

open Parity

variable {r j a g q : ℕ}

open Coins

variable {P : MultiTapePTM k Bool Q} {w : List Bool} {v : ℝ}

theorem bit_width (k : ℕ) (Q : Type) (T S : ℕ) : 0 < costBits k Q T S := by
  have hs : 0 < Nat.size (3*(Nat.card Q+1)) := Nat.size_pos.mpr (by omega)
  unfold costBits snapshotBitBudget
  omega

theorem seed_average (P : MultiTapePTM k Bool Q) (T S j : ℕ) (w : List Bool)
    (i : Mark p q) (z : Point d) :
    ∑ σ : Coins.Table T, hit (chosen P d S j w i σ) z =
      (Fintype.card (Coins.Table T) : ℝ) * chance P T S j w i z := by
  have he (σ : Coins.Table T) :
      hit (chosen P d S j w i σ) z = ticket (short P S j w i z (drawAt P w i σ z)) := by
    simp only [hit,chosen,ticket,mem_filter,mem_univ,true_and]
  rw [sum_congr rfl (fun σ _ => he σ)]
  exact table_chance P (pair p q w z) (wall d i) (short P S j w i z)

variable [Finite Q] (H : Budget P d p q T S) (w : List Bool) (i : Mark p q)
include H

theorem Budget.partition (σ : Coins.Table T) (hj : 0 < j) :
    Partitioned j (chosen P d S j w i σ) := by
  let _ := Fintype.ofFinite Q
  refine ⟨Stamp k Q T S,key P S w i σ,?_,fun _ hx _ hy => H.splice w i σ hx hy⟩
  refine stamp_bound (card_canonicalSnapshot_lt_two_pow _ _ _)
    (bit_width k Q T S) hj ?_
  let _ : DecidableEq (Stamp k Q T S) := Classical.typeDecidableEq _
  intro l hl
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hl
  change costBits k Q T S * (pack _ (trace P w i z (drawAt P w i σ z))).length < j
  rw [pack_length (H.fits _ _ _ hz)]
  exact (mem_filter.mp hz).2.2

theorem Budget.mixture (hj : 0 < j) :
    Mixture j (fun z : Point d => chance P T S j w i z) :=
  ⟨Coins.Table T,inferInstance,inferInstance,chosen P d S j w i,
    fun σ => H.partition w i σ hj,seed_average P T S j w i⟩


end Witness

end QGCT.Catalog.Split
