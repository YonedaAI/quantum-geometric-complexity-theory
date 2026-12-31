module

public import QGCT.Gap.CutBoost
public import QGCT.Gap.CutRealize

/-!
# Integer bounds with an arbitrary real lower estimate
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Cover

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Branch

variable {n m b c : ℕ} {ρ : BitString m → BitString n} {r s : ℝ}
  {f : BooleanFunction n} {u : BooleanFunction m} {i : Fin n}

variable {N d t : ℕ}

structure Fund (f : BooleanFunction n) (N : ℕ) (r : ℝ) : Prop where
  bound : Bound f N ⌈r⌉₊
  onto : Function.Surjective f

theorem Fund.mono (h : Fund f N r) (hs : s ≤ r) : Fund f N s :=
  ⟨h.bound.down (Nat.ceil_mono hs),h.onto⟩

theorem Fund.exactly (h : Fund f N (c:ℝ)) : Bound f N c := by
  have he := @h.bound
  rwa [Nat.ceil_natCast] at he

theorem Fund.restored (h : Fund f N r) {Z : Multiset (Pool n)}
    (hr : Run (binRules n) (Z + N • {∅}) (Z + N • {{f}}) c) :
    r ≤ (c:ℝ) := Nat.ceil_le.mp (h.bound hr)

theorem Fund.reserve (h : Fund f N r) (R : ℕ) : r ≤ (reserveCost {f} R N:ℝ) :=
  Nat.ceil_le.mp (h.bound.reserve R)

theorem Score.fund (h : Score f r) (N : ℕ) : Fund f N ((N:ℝ)*r) := by
  refine ⟨?_,h.onto⟩
  intro Z k hr
  exact Nat.ceil_le.mpr (h.credit.restored (Z := Z) (by rw [add_comm,add_comm _ Z]; exact hr))

theorem Fund.single (h : Fund (f ∘ pin i false) N (c:ℝ)) (hu : Uses f i) :
    Fund f N (↑(c+N:ℕ):ℝ) := by
  have hρ : Simple (pin i false) := by
    intro j h
    by_cases he : j = i
    · subst j
      exact (h ⟨false,funext fun _ => by simp [pin]⟩).elim
    exact ⟨j,fun _ => Function.update_of_ne he _ _⟩
  have hp : Pinned (pin i false) i := constant (a := false) (funext fun _ => by simp [pin])
  have hd : 1 ≤ (paid (pin i false) {f}).card := card_pos.mpr
    ⟨_,charge hp (Set.mem_singleton _) hu (live_of_surjective rfl h.onto)⟩
  refine ⟨?_,surjective_of_uses hu⟩
  rw [Nat.ceil_natCast]
  exact (h.exactly.restrict hρ rfl h.onto hd).down (by simp)

theorem Fund.pivot (hu : Uses f i) (hl : Fund (f ∘ pin i false) N (c:ℝ))
    (hr : Fund (f ∘ pin i true) N (d:ℝ)) :
    Fund f N (↑((c+d+3*N+1)/2:ℕ):ℝ) := by
  refine ⟨?_,surjective_of_uses hu⟩
  rw [Nat.ceil_natCast]
  have hv : ∀ a, Function.Surjective (f ∘ pin i a) := by
    rintro (_|_)
    · exact hl.onto
    exact hr.onto
  exact Bound.pivot hu hv hl.exactly hr.exactly

end QGCT.Gap.Slices.Cut.Cover
