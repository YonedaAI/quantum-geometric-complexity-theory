module

public import QGCT.Quantum.EchoSchedule

/-!
# Removing the centers too close to exceptional multiplicities
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

variable {V W I : Type} {r s t H D n q L b k : ℕ}
    {T : Finset ℕ}

open scoped Classical

variable [Fintype V] {G : Venue V 6} {a : V → ℕ} {X Y : I → V}
    {S : Finset I}

def Timely (a : V → ℕ) (L r : ℕ) (T : Finset ℕ) (t : ℕ) (v : V) :=
  a v ≤ hubs L r → t+1+a v ≤ r ∧ ∀ u ∈ T, t < u → t+1+a v ≤ u

def Clear (G : Venue V 6) (X : I → V) (a : V → ℕ)
    (L r : ℕ) (T : Finset ℕ) (S : Finset I) :=
  ∀ t ∈ T, ∀ i ∈ S, ∀ v ∈ G.shell (X i) t, Timely a L r T t v

def erring (G : Venue V 6) (X : I → V) (a : V → ℕ)
    (L r : ℕ) (T : Finset ℕ) (S : Finset I) (t : ℕ) :=
  S.filter fun i => ∃ v ∈ G.shell (X i) t, ¬Timely a L r T t v

lemma Schedule.early (p : Schedule a L n q r T) (ht : t ∈ T) : t < r := by
  obtain ⟨D,h,_⟩ := p t ht
  omega

lemma Schedule.few (p : Schedule a L n q r T) (G : Venue V 6)
    (hX : Function.Injective X) (S : Finset I) (ht : t ∈ T) :
    200*q*(erring G X a L r T S t).card ≤ n := by
  obtain ⟨D,h₁,h₂,h₃⟩ := p t ht
  let B := band a D (hubs L r)
  have he : (erring G X a L r T S t).card ≤ (B.biUnion fun v => G.ball v (t+1)).card := by
    apply card_le_card_of_injOn X _ hX.injOn
    intro i hi
    obtain ⟨v,hv,hn⟩ := (mem_filter.mp hi).2
    have hb : v ∈ B := by
      have h : a v ≤ hubs L r := by by_contra! h; exact hn (fun hh => (not_le_of_gt h hh).elim)
      have hg : D < a v := by
        by_contra! h'
        exact hn (fun _ => ⟨by omega,fun u hu he => by have := h₂ u hu he;omega⟩)
      exact mem_filter.mpr ⟨mem_univ _,hg,h⟩
    exact mem_biUnion.mpr ⟨v,hb,G.reverse (mem_sdiff.mp hv).1⟩
  have hs := sum_le_sum (s:=B) fun v _ => G.card_bound v (t+1)
  rw [sum_const,smul_eq_mul,mul_comm] at hs
  refine (Nat.mul_le_mul_left _ (he.trans (card_biUnion_le.trans hs))).trans ?_
  rw [← mul_assoc]
  exact h₃

end QGCT.Quantum.Echo
