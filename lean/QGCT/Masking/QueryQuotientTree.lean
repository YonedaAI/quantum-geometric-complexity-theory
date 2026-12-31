module

public import QGCT.Masking.QueryQuotientCost

/-!
# Recursive linear quotients for high Boolean differences

At depth zero the table factors through an m-bit binary quotient.
At each positive depth every coordinate difference is required to
satisfy the previous condition. The quotient can vary with the path.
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

def directions (n : ℕ) := insert (origin n) (univ.image (@Noise.oneBit n))

def Tree (m : ℕ) : ℕ → BooleanFunction n → Prop
  | 0, u => ∃ P : Chart n m, P.Fixed u
  | r+1, u => ∀ a ∈ directions n, Tree m r (diff u a)

theorem Tree.fixed {P : Chart n m} (h : P.Fixed g) (r : ℕ) : Tree m r g := by
  induction r generalizing g with
  | zero => exact ⟨P,h⟩
  | succ _ ih => exact fun a _ => ih (h.diff a)

theorem Tree.twisted {P : Chart n m} (hg : P.Fixed g) (hf : Noise.Low (r+1) f) :
    Tree m r (combine f g) := by
  induction r generalizing f g with
  | zero =>
    refine ⟨P,fun x y he => ?_⟩
    simp only [combine,hg x y he,hf.constant]
  | succ r ih =>
    intro a _
    rw [Noise.diff_combine]
    exact ih (hg.diff a) (hf a)

theorem front_chart (m n : ℕ) :
    ∃ P : Chart (m+n) m, P.drop = front m n := by
  refine ⟨⟨front m n,fun x => Fin.append x (origin n),fun _ _ => rfl,?_,fun x => front_append x _⟩,rfl⟩
  intro x y
  apply_fun (fun z => (front m n z,back m n z))
  · change (front m n _,back m n _) = (shift (front m n (Fin.append x (origin n)))
      (front m n (Fin.append y (origin n))),shift (back m n (Fin.append x (origin n)))
      (back m n (Fin.append y (origin n))))
    simp
  intro x y he
  rw [← append_front_back x,← append_front_back y,(Prod.mk.inj he).1,(Prod.mk.inj he).2]

theorem padded (f : BooleanFunction m) (p r : ℕ) : Tree m r (pad p f) := by
  obtain ⟨P,hP⟩ := front_chart m p
  apply Tree.fixed (P := P)
  intro x y he
  rw [hP] at he
  exact congrArg f he

def Shared (m : ℕ) : ℕ → BooleanFunction n → BooleanFunction n → Prop
  | 0, u, v => ∃ P : Chart n m, P.Fixed u ∧ P.Fixed v
  | r+1, u, v => ∀ a ∈ directions n, Shared m r (diff u a) (diff v a)

theorem Shared.symm (h : Shared m r f g) : Shared m r g f := by
  induction r generalizing f g with
  | zero => obtain ⟨P,hf,hg⟩ := h; exact ⟨P,hg,hf⟩
  | succ _ ih => exact fun a ha => ih (h a ha)

theorem Shared.tree (h : Shared m r f g) : Tree m r f := by
  induction r generalizing f g with
  | zero => obtain ⟨P,hf,_⟩ := h; exact ⟨P,hf⟩
  | succ _ ih => exact fun a ha => ih (h a ha)

theorem Near.shared (h : Near f g (c+1) (2*t) ε) (ht : 2^r ≤ t) (he : Allows n ε)
    (hg : Tree m r g) : Shared m (r+1) f g := by
  induction r generalizing t f g with
  | zero =>
    obtain ⟨P,hP⟩ := hg
    exact fun x _ => ⟨P,h.fixed ht he hP _,hP.diff x⟩
  | succ r ih =>
    intro x hx
    rw [pow_succ,mul_comm] at ht
    have hw := h.lower ht
    rw [two_mul] at hw
    exact ih (hw.diff x) le_rfl (hg x hx)

end Coherent.Quotients

end QGCT.Masking
