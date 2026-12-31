module

public import QGCT.Gap.DirectProject

/-!
# Lifting the one-block promise by induction

The direct sum follows from the lower bound of ten
binary gates on one block even when two rejected rows
are left unspecified.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {I : Type} {e : I × Vertex ≃ Fin n}

theorem direct_of_promise (hp : PromiseLower) (m : ℕ) {n : ℕ}
    (e : Fin m × Vertex ≃ Fin n) : FullLower e := by
  induction m generalizing n with
  | zero => intro _ Q _; simp
  | succ m ih =>
    intro _ P ht
    by_cases h : m = 0
    · subst m
      have hn := block_size e
      have hh := strict_network e ht
      rw [Fintype.card_fin] at hh
      omega
    have : Nonempty (Fin m) := ⟨⟨0,Nat.pos_of_ne_zero h⟩⟩
    by_contra! hc
    obtain ⟨L,hl,hL⟩ := cheap_clean ht (ih finProdFinEquiv) hc
    have hs := local_sum hp ht hl hL
    rw [Fintype.card_fin] at hs
    have hn := block_size e
    have hb := ht.budget
    rw [base_card] at hb
    omega

end QGCT.Gap.PairTests
