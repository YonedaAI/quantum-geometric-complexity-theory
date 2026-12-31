module

public import QGCT.Masking.QuerySignalGrid

/-!
# Edit alignment down the derivative tree
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

open Noise (Low combine diff)

variable {β γ δ : ℝ}

variable {P : Chart n m} {q : ℕ}

open Noise (weight failures shift_assoc)

def Aligned (q : ℕ) : ℕ → BooleanFunction n → BooleanFunction n → Prop
  | 0, f, g => ∃ u, IsTranslate u g ∧ Noise.edits f u ≤ q
  | r+1, f, g => ∀ a ∈ directions n, Aligned q r (diff f a) (diff g a)

theorem aligned (h : Near f g (c+1) (2^(r+1)) ε) (hg : Tree m r g)
    (he : ε*2^n ≤ (q:ℝ)) (hw : Approx f g (2^(r+1)*d) δ)
    (hd : m<d+Nat.clog 2 (d+1)) (hx : (δ+2*d*q/2^n)*2^m < 2) :
    Aligned q (r+1) f g := by
  induction r generalizing f g with
  | zero =>
    obtain ⟨P,hP⟩ := hg
    exact fun x _ => repaired_translate h hP he hw hd hx x
  | succ r ih =>
    intro a ha
    rw [pow_succ',two_mul] at h
    rw [pow_succ',mul_assoc] at hw
    exact ih (h.diff a) (hg _ ha) (hw.diff a)

theorem edits_comm (f g : BooleanFunction n) : Noise.edits f g = Noise.edits g f := by
  simp [Noise.edits,ne_comm]

theorem Aligned.symm (h : Aligned q r f g) : Aligned q r g f := by
  induction r generalizing f g with
  | zero =>
    obtain ⟨u,⟨a,rfl⟩,he⟩ := h
    refine ⟨f ∘ shift a,⟨a,rfl⟩,?_⟩
    rw [edits_comm]
    apply le_trans _ he
    rw [edits_sum,edits_sum]
    exact le_of_eq (Fintype.sum_equiv (Rigidity.translate a) _ _
      fun x => by simp [Rigidity.translate_apply])
  | succ r ih =>
    exact fun a ha => ih (h a ha)

def repairCost (n q : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s+n+q*(2*n+2)+10
  | r+1, s => 1+n*(repairCost n q r (2*(n+s)+4)+6)

theorem Aligned.cost (h : Aligned q r f g) (hg : R g ≤ s) (hr : Regular R)
    (he : @R = @size ∨ @R = @batchSize) :
    R f ≤ repairCost n q r s := by
  induction r generalizing f g s with
  | zero =>
    obtain ⟨_,⟨a,rfl⟩,hu⟩ := h
    rw [repairCost]
    have hh : Noise.edits f (translates g a)*(2*n+2) ≤ q*(2*n+2) := Nat.mul_le_mul_right _ hu
    have ht := Noise.aligned_cost f g a
    rcases he with rfl|rfl <;> omega
  | succ r ih =>
    rw [repairCost]
    apply hr.integrate
    intro i
    apply ih (h _ (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))))
    exact (hr.step _ _).trans (by gcongr)

end Coherent.Quotients.Fusion

end QGCT.Masking
