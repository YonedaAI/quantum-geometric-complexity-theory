module

public import QGCT.Quantum.RoutingCycle

/-!
# Linear positions along a directed tour

Number vertices from the successor of the test arc to its tail.
The orientation of a three-arc exchange is determined by this order.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {m : ℕ} {π ρ : Perm (Fin m)} {a b x y p q : Fin m}

/-- The order starts at the vertex following a and ends at a. -/
structure Order (π : Perm (Fin m)) (a : Fin m) where
  pos : Fin m → ℕ
  bound : ∀ p, pos p < m
  spec : ∀ p, (π ^ pos p) (π a) = p
  unique : ∀ (p) i, i < m → (π ^ i) (π a) = p → pos p = i
  last : pos a + 1 = m

theorem order (hπ : π.IsCycleOn Set.univ) (a : Fin m) : Nonempty (Order π a) := by
  have h : π.IsCycleOn (↑(univ : Finset (Fin m)) : Set (Fin m)) := by simpa
  have hm : 0 < m := Nat.pos_of_ne_zero fun he => by have := a.isLt;omega
  have he (p) : ∃ i < m, (π ^ i) (π a) = p := by
    simpa only [card_univ,Fintype.card_fin] using h.exists_pow_eq (mem_univ _) (mem_univ p)
  choose f hf eq using he
  have hu (p) (i : ℕ) (hi : i < m) (ht : (π ^ i) (π a) = p) : f p = i := by
    have e := (h.pow_apply_eq_pow_apply (mem_univ (π a))).mp ((eq p).trans ht.symm)
    rw [card_univ,Fintype.card_fin] at e
    exact e.eq_of_lt_of_lt (hf p) hi
  refine ⟨⟨f,hf,eq,hu,?_⟩⟩
  have ht : (π^(m-1)) (π a) = a := by
    rw [← Perm.mul_apply,← pow_succ,Nat.sub_add_cancel hm]
    simpa only [card_univ,Fintype.card_fin] using h.pow_card_apply (mem_univ a)
  rw [hu a (m-1) (by omega) ht,Nat.sub_add_cancel hm]

namespace Order

variable (o : Order π a)

lemma inj : Function.Injective o.pos := by
  intro u v h
  exact (o.spec u).symm.trans ((congrArg (fun n => (π^n) (π a)) h).trans (o.spec v))

lemma start : o.pos (π a) = 0 :=
  o.unique _ 0 (Nat.zero_le a.val |>.trans_lt a.isLt) (by simp)

lemma before (ne : p ≠ a) : o.pos p < o.pos a := by
  have := o.bound p
  have := o.last
  have : o.pos p ≠ o.pos a := fun e => ne (o.inj e)
  omega

lemma next (ne : p ≠ a) : o.pos (π p) = o.pos p+1 := by
  have := o.before ne
  have := o.last
  exact o.unique _ _ (by omega) (by rw [pow_succ',Perm.mul_apply,o.spec])

/-- A predicate passes along any uninterrupted part of the tour. -/
theorem segment (P : Fin m → Prop) (hp : P p) (hq : o.pos p ≤ o.pos q)
    (step : ∀ t, o.pos p ≤ o.pos t → o.pos t < o.pos q → P t → P (π t)) : P q := by
  have spread (n : ℕ) (hn : o.pos p ≤ n) (hb : n ≤ o.pos q) : P ((π ^ n) (π a)) := by
    induction n,hn using Nat.le_induction with
    | base => rwa [o.spec]
    | succ n hn ih =>
      rw [pow_succ',Perm.mul_apply]
      have he := o.unique _ n (show n < m by have := o.bound q;omega) rfl
      exact step _ (he.symm ▸ hn) (by rw [he];omega) (ih (by omega))
  simpa only [o.spec] using spread (o.pos q) hq le_rfl

end Order

end QGCT.Quantum.Routing
