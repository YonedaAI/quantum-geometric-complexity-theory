module

public import QGCT.Gap.DirectRoute

/-!
# Simulating a gate after restriction

A partial binary operation whose first argument has
a controlling value extends to a total operation with
that property. It still costs at most one normalized
gate. A constant argument reduces the cost to zero.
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

variable {r : ℕ} {S T : Pool r} {u v w : Wire r} {ρ : BitString r → BitString n}

/-- Free choice of input and output signs. -/
abbrev Signed (S : Pool r) (k : ℕ) := Record (fun _ => False) S k

theorem table (h : Step D z x y) :
    ∃ F : Bool → Bool → Bool, (∀ a, F (x a) (y a) = z a) ∧ ∃ α c, ∀ b, F α b = c := by
  obtain ⟨α,ha⟩ := h.left
  have hc : ∃ c, ∀ a, x a = α → z a = c := by
    by_cases hp : ∃ p, x p = α
    · obtain ⟨p,hp⟩ := hp
      exact ⟨z p,fun a he => ha a p he hp⟩
    exact ⟨false,fun a he => (hp ⟨a,he⟩).elim⟩
  obtain ⟨c,hc⟩ := hc
  let F : Bool → Bool → Bool := fun a b =>
    if h : ∃ s, x s = a ∧ y s = b then z h.choose else c
  refine ⟨F,?_,α,c,?_⟩
  · intro s
    have he : ∃ t, x t = x s ∧ y t = y s := ⟨s,rfl,rfl⟩
    rw [show F (x s) (y s) = z he.choose from dite_eq_left he]
    exact by_contra fun hn => (h.dep _ _ hn).elim
      (fun h => h he.choose_spec.1) (fun h => h he.choose_spec.2)
  intro b
  unfold F
  split
  · next hh => exact hc _ hh.choose_spec.1
  rfl

theorem Record.increase (h : Signed S k) (he : k ≤ m) : Signed S m := by
  obtain ⟨Q,hq,hb⟩ := h
  exact ⟨Q,hq,hb.trans he⟩

theorem Record.reuse (h : Signed S k) (hu : u ∈ S)
    (he : ∀ a b, w a ≠ w b → u a ≠ u b) : Signed (insert w S) k := by
  obtain ⟨Q,hq,hb⟩ := h
  refine ⟨Q,?_,hb⟩
  intro v hv
  rcases Set.mem_insert_iff.mp hv with rfl|hv
  · by_cases hn : normalize v = fun _ => false
    · exact Or.inl hn
    unfold Seen
    rw [unary (x:=u) (by intro a b; simpa [normalize] using he a b) hn]
    exact hq _ hu
  exact hq _ hv

theorem Record.controlled (h : Signed S k) (hu : u ∈ S) (hv : v ∈ S)
    {F : Bool → Bool → Bool} {α c : Bool} (hc : ∀ b, F α b = c) :
    Signed (insert (fun a => F (u a) (v a)) S) (k+1) := by
  by_cases hr : ∃ b, F (!α) b = c
  · obtain ⟨b,hb⟩ := hr
    have hh (a : Bool) : F a b = c := by
      by_cases he : a = α
      · exact he.symm ▸ hc b
      have ha : a = !α := by revert he; cases a <;> cases α <;> decide
      exact ha.symm ▸ hb
    refine h.binary hu hv (depends_normalize ?_) (fun _ _ h => h.elim)
      (Stops.normalize ⟨α,?_⟩) (Stops.normalize ⟨b,?_⟩)
    · intro a b he
      by_contra! hn
      exact he (congrArg₂ F hn.1 hn.2)
    · intro s t hs ht
      simp [hs,ht,hc]
    intro s t hs ht
    simp [hs,ht,hh]
  apply Record.increase _ (Nat.le_succ _)
  apply Record.reuse h hu
  intro a b hn he
  rw [he] at hn
  by_cases he' : u b = α
  · exact hn (by simp [he',hc])
  have ha : u b = !α := by revert he'; cases u b <;> cases α <;> decide
  rw [ha] at hn
  exact hn (other_value (fun h => hr ⟨v a,h.symm⟩) (fun h => hr ⟨v b,h.symm⟩))

theorem Record.simulate (h : Signed S k) (hu : u ∈ S) (hv : v ∈ S)
    {F : Bool → Bool → Bool} {α c : Bool} (hc : ∀ b, F α b = c)
    (A B : Prop) [Decidable A] [Decidable B]
    (ha : ¬ A → ∀ s t, u s = u t) (hb : ¬ B → ∀ s t, v s = v t) :
    Signed (insert (fun a => F (u a) (v a)) S) (k + if A ∧ B then 1 else 0) := by
  by_cases h' : A ∧ B
  · rw [ite_eq_left h']
    exact Record.controlled h hu hv hc
  rw [ite_eq_right h',Nat.add_zero]
  rcases not_and_or.mp h' with hn|hn
  · exact Record.reuse h hv (fun a b he hh => he (congrArg₂ F (ha hn a b) hh))
  exact Record.reuse h hu (fun a b he hh => he (congrArg₂ F hh (hb hn a b)))

end QGCT.Gap.PairTests
