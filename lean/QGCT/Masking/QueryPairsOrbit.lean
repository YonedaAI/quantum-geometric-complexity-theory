module

public import QGCT.Masking.QueryPairsModes

/-!
# Orbit relations and a diagonal restriction

Two addresses are related if every function invariant under the
listed directions agrees on them. This avoids choosing coset
representatives and lets a diagonal restriction lift to an orbit
of the diagonal.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical

namespace Coherent.Pairs

open Chain

variable {n k : ℕ} {F : System n k} {L : List (Dir n)} {x y z : BitString n}

def Related (L : List (Dir n)) (x y : BitString n) : Prop :=
  ∀ u : BitString n → ℂ, (∀ a ∈ L, ∀ b, u (shift a.val b) = u b) → u x = u y

theorem Related.refl (L : List (Dir n)) (x : BitString n) : Related L x x :=
  fun _ _ => rfl

theorem Related.symm (h : Related L x y) : Related L y x := fun u hu => (h u hu).symm

theorem Related.trans (h : Related L x y) (h' : Related L y z) : Related L x z :=
  fun u hu => (h u hu).trans (h' u hu)

theorem related_move {a : Dir n} (h : a ∈ L) (e : BitString k) (x : Tuple n k) (i : Fin k) :
    Related L (move a.val e x i) (x i) := by
  intro u hu
  cases he : e i <;> simp [move,pair,he,hu a h]

abbrev Edge (k : ℕ) := Fin k × Fin k

def route (p : Edge k) (i : Fin k) := if i = p.1 then p.2 else i

def identify (p : Edge k) (x : Tuple n k) : Tuple n k := x ∘ route p

theorem identify_update (p : Edge k) (x : Tuple n k) :
    identify p x = Function.update x p.1 (x p.2) := by
  funext i
  by_cases hi : i = p.1 <;> simp [identify,route,hi]

theorem identify_self {x : Tuple n k} {p : Edge k} (h : x p.1 = x p.2) : identify p x = x := by
  rw [identify_update,← h,Function.update_eq_self]

theorem identify_pair (p : Edge k) (x : Tuple n k) :
    identify p x p.1 = identify p x p.2 := by
  by_cases h : p.2 = p.1 <;> simp [identify,route,h]

theorem Stable.identify (h : Stable F) (p : Edge k) : Stable (fun x => F (Pairs.identify p x)) := by
  intro L a ha e x
  exact h L a ha (e ∘ route p) (Pairs.identify p x)

theorem Stable.related (h : Stable F) (p : Edge k) (x : Tuple n k)
    (he : Related L (x p.1) (x p.2)) : F x L = F (Pairs.identify p x) L := by
  let u : BitString n → ℂ := fun z => F (Function.update x p.1 z) L
  have hu : ∀ a ∈ L, ∀ b, u (shift a.val b) = u b := by
    intro a ha b
    let e : BitString k := fun i => decide (i = p.1)
    have hh : Function.update x p.1 (shift a.val b) = move a.val e (Function.update x p.1 b) := by
      funext i
      by_cases hi : i = p.1 <;> simp [move,pair,e,hi]
    unfold u
    rw [hh,h L a ha]
  simpa only [u,Function.update_eq_self,identify_update] using he u hu

theorem Avoids.related {E : Finset (Edge k)} (h : Avoids F E) (hf : Stable F) (x : Tuple n k)
    {p : Edge k} (hp : p ∈ E) (hr : Related L (x p.1) (x p.2)) : F x L = 0 := by
  rw [hf.related p x hr,h _ p hp (identify_pair p x)]
  rfl

end Coherent.Pairs

end QGCT.Masking
