module

public import QGCT.Masking.QueryProjectiveRecognition

/-!
# Low-order agreement certifies the structural promise

Every leaf may use its own quotient and linear phase. At odd powers
ordinary quotient promises are themselves preserved. The order needed
for recognition is independent of the ambient width.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients

open Noise (diff combine)

variable {n m r c t d k : ℕ} {f g : BooleanFunction n} {u v : BooleanFunction m}
    {ε : ℝ}


variable {P : Chart n m} {x y z : BitString n}

def PhaseTree (m : ℕ) : ℕ → BooleanFunction n → Prop
  | 0, f => ∃ P : Chart n m, P.Projective f
  | r+1, f => ∀ z ∈ directions n, PhaseTree m r (diff f z)

theorem Tree.phase (h : Tree m r f) : PhaseTree m r f := by
  induction r generalizing f with
  | zero =>
    obtain ⟨P,hP⟩ := h
    exact ⟨P,hP.projective⟩
  | succ _ ih => exact fun z hz => ih (h z hz)

theorem PhaseTree.tree (h : PhaseTree m r f) : Tree m (r+1) f := by
  induction r generalizing f with
  | zero =>
    obtain ⟨P,hP⟩ := h
    exact fun z _ => ⟨P,hP.diff z⟩
  | succ _ ih => exact fun z hz => ih (h z hz)

theorem split_order (h : 2^(r+1) ≤ t) : 2^r ≤ t/2 := by
  rw [Nat.le_div_iff_mul_le (by decide),← pow_succ]
  exact h

theorem Near.phase_tree (h : Near f g (c+1) (2*t) ε) (ht : 2^r ≤ t)
    (he : Allows n ε) (hg : PhaseTree m r g) : PhaseTree m r f := by
  induction r generalizing f g t with
  | zero =>
    obtain ⟨P,hP⟩ := hg
    exact ⟨P,(h.projective (P := P) ht he).mpr hP⟩
  | succ r ih => exact fun z hz => ih (h.restrict z) (split_order ht) (hg z hz)

theorem Near.tree (h : Near f g (c+1) (2*t) ε) (ht : 2^r ≤ t)
    (he : Allows n ε) (ho : Odd (c+1)) (hg : Tree m r g) : Tree m r f := by
  induction r generalizing f g t with
  | zero =>
    obtain ⟨P,hP⟩ := hg
    exact ⟨P,h.fixed_odd ht he ho hP⟩
  | succ r ih => exact fun z hz => ih (h.restrict z) (split_order ht) (hg z hz)

theorem Near.recognizes (h : Near f g (c+1) (2*t) ε) (ht : 2^r ≤ t)
    (he : Allows n ε) (m : ℕ) :
    (PhaseTree m r f ↔ PhaseTree m r g) ∧
    (Odd (c+1) → (Tree m r f ↔ Tree m r g)) :=
  ⟨⟨h.symm.phase_tree ht he,h.phase_tree ht he⟩,
    fun ho => ⟨h.symm.tree ht he ho,h.tree ht he ho⟩⟩

def iterate (f : BooleanFunction n) : List (BitString n) → BooleanFunction n
  | [] => f
  | a::xs => iterate (diff f a) xs

theorem Near.leaves (h : Near f g (c+1) (2*t) ε) (xs : List (BitString n))
    (ht : 2^xs.length ≤ t) (he : Allows n ε) (P : Chart n m) :
    (P.Projective (iterate f xs) ↔ P.Projective (iterate g xs)) ∧
    (Odd (c+1) → (P.Fixed (iterate f xs) ↔ P.Fixed (iterate g xs))) := by
  induction xs generalizing t f g with
  | nil =>
    exact ⟨h.projective ht he,fun ho => ⟨h.symm.fixed_odd ht he ho,h.fixed_odd ht he ho⟩⟩
  | cons a xs ih => exact ih (h.restrict a) (split_order ht)

end Coherent.Quotients

end QGCT.Masking
