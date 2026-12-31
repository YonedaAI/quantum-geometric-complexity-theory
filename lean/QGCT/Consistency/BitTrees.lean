module

public import QGCT.Consistency.AdaptiveQuery

/-!
# Decision trees of arbitrary full-input Boolean observations

Each internal node asks any entire-slice Boolean question. Charge
that question its optimal deterministic CSLib sequential price at
this length. Subsequent questions and terminal reports may depend
on the complete preceding path. Sibling charges use the maximum.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Stack

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}

open QGCT.Consistency.Messages


open Cslib.Complexity.UniformDiagonalization
open Filter

variable {L : Word → Word} {f : Word → Bool} {D : Word → Bool} {E : Finset Word}

def ask (f : Word → Bool) (x : Word) := [f x]

def answer (x : Word) := x.getD 0 false

def fee (f : Word → Bool) (n : ℕ) := price {x | f x = true} n

theorem read (f : Word → Bool) (n : ℕ) : Adaptive n (ask f) 1 4 (fee f n) := by
  obtain ⟨k,Q,hQ,M,T,S,h,hb⟩ := price_le.mp (le_refl (fee f n))
  have hh := Locks.computes h
  refine Adaptive.read (K := 1) ⟨?_,k,Q,hQ,M,T,S,⟨?_,?_,?_⟩,hb⟩
  · exact ⟨fun x _ => f x,fun _ _ _ _ he => congrArg (fun a => [a]) (congrFun he 0)⟩
  · exact fun x hx => hh _ hx.1
  · exact fun _ _ => le_rfl
  exact fun _ hx _ he => (hh _ hx).1.unique he

inductive Tree (n : ℕ) : (Word → Word) → ℕ → ℕ → Prop where
  | leaf (x : Word) : Tree n (fun _ => x) 0 0
  | branch {F : Bool → Word → Word} {r t : ℕ} (f : Word → Bool)
      (child : ∀ a, Tree n (F a) r t) :
      Tree n (fun x => F (f x) x) (r+1) (fee f n+t)
  | relax {L : Word → Word} {r t c s : ℕ} (H : Tree n L r t) (hr : r ≤ c) (ht : t ≤ s) :
      Tree n L c s

theorem Tree.adaptive (H : Tree n L r t) : Adaptive n L r (4*r) t := by
  induction H with
  | leaf x => exact Adaptive.fixed x
  | @branch F r t f _ ih =>
    have hh := (read f n).follow (F := fun a => F (answer a)) (fun a => ih _)
    rw [Nat.add_comm 1 r,show 4+4*r = 4*(r+1) by omega] at hh
    exact hh
  | relax _ hr ht ih => exact ih.weaken hr (Nat.mul_le_mul_left _ hr) ht

theorem Tree.price (H : Tree n L r t)
    (hf : ∀ x : Word, x.length = n → (D (L x) = true ↔ x ∈ Prefix.sat.language))
    (hn : 315 ≤ n) : (n-283-64*r)^2 ≤ 32*t := by
  simpa only [← Nat.mul_assoc] using H.adaptive.bound hf hn

theorem Tree.length (H : Tree n L r t)
    (hf : ∀ x : Word, x.length = n → (D (L x) = true ↔ x ∈ Prefix.sat.language))
    (hn : 315 ≤ n) : n ≤ 283+64*r+Nat.sqrt (32*t) := by
  have hh := H.price hf hn
  rw [pow_two] at hh
  have := Nat.le_sqrt.mpr hh
  omega

theorem Tree.indexed (a : ℕ) (H : Tree n L r t)
    (hf : ∀ x : Word, x.length = n → pIndexed (a,x) = D (L x))
    (hn : 315 ≤ n) (hb : 32*t < (n-283-64*r)^2) :
    ∃ x y z, Defect (fun w => pIndexed (a,w)) n x y z :=
  Stack.indexed a H.adaptive hf hn (by simpa only [← Nat.mul_assoc] using hb)

theorem Tree.tested (H : Tree n L r t) (hc : Tested L n q E) (hn : 2304 ≤ n)
    (hr : 4*r ≤ quota n) (he : E.card ≤ 2^(quota n-1+n/32)) :
    n^2 ≤ 128*t ∨ 2^(quota n-r-1) ≤ 36*q^2 := by
  have := (Locks.room hn).1
  exact H.adaptive.full_input hc hn hr (by omega) he

theorem Tree.queries (d : ℕ) :
    ∀ᶠ n in atTop, ∀ r ≤ quota n/4, ∀ (L : Word → Word) t (E : Finset Word),
    E.card ≤ 2^(quota n-1+n/32) → Tree n L r t → Tested L n ((n+1)^d) E →
      n^2 ≤ 128*t := by
  filter_upwards [stable d] with n hn
  intro r hr L t E he H h
  exact hn r (by omega) _ (by omega) L t E he H.adaptive h

end QGCT.Consistency.Stack
