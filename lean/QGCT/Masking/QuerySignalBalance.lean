module

public import QGCT.Masking.QuerySignalLaw

/-!
# A balanced ambiguity invisible to arbitrary odd-order data

Adding a leading affine bit zeroes the odd moments. Conditioning on
its shift preserves the coherent comparison for the sparse tail, with
no dependence on workspace dimension.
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

theorem pad_edits (f g : BooleanFunction n) :
    Noise.edits (n := n+1) (f ∘ rest) (g ∘ rest) = 2*Noise.edits f g := by
  unfold Noise.edits
  have h {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P] :
      #{i | P i} = ∑ i, if P i then 1 else (0:ℕ) := by simp
  rw [h,h,Tagged.sum_push]
  simp [two_mul]

def leading (n : ℕ) (b : Bool) : BooleanFunction (n+1) := fun x => x 0 ^^ b

theorem padded_accept (E : Experiment (n+1) t) (f : BooleanFunction n) (b : Bool) :
    ∑ a, (Free.masked E (leading n b)).accept (translates (f ∘ rest) a) =
      2 * ∑ y : BitString n, E.accept (translates (balance f) (push b y)) := by
  rw [Tagged.sum_push]
  have hu (z : Bool) (y : BitString n) :
      (Free.masked E (leading n b)).accept (translates (f ∘ rest) (push z y)) =
        E.accept (translates (balance f) (push b y)) := by
    rw [Free.masked_eval]
    apply congrArg E.accept
    funext x
    simp only [Noise.combine,leading,translates,Function.comp_apply,balance,Noise.rest_shift,
      Noise.rest_push]
    rfl
  simp only [hu,Fintype.sum_bool,two_mul]

theorem balance_close (h : Coherent.Close (n := n+1) (f ∘ rest) (g ∘ rest) t ε) :
    Coherent.Close (balance f) (balance g) t ε := by
  intro Z hZ x hx U A hs hA
  let E : Experiment (n+1) t := ⟨Z,x,hx,U,A,hs,hA⟩
  let V (f : BooleanFunction n) (b : Bool) :=
    ∑ y : BitString n, E.accept (translates (balance f) (push b y))
  have hv (b : Bool) : 2*|V f b - V g b| ≤ ε*2^(n+1) := by
    have hu := Free.raw_single h (Free.masked E (leading n b))
    rw [padded_accept,padded_accept,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hu
    exact hu
  change |(∑ a, E.accept (translates (balance f) a)) -
    ∑ a, E.accept (translates (balance g) a)| ≤ _
  rw [Tagged.sum_push,Tagged.sum_push,Fintype.sum_bool,Fintype.sum_bool,
    add_sub_add_comm]
  apply (abs_add_le ..).trans
  exact le_of_mul_le_mul_left (by rw [mul_add,two_mul (ε*_)]; exact add_le_add (hv _) (hv _))
    (by norm_num : (0:ℝ)<2)

theorem close_balanced_edits (hf : Noise.edits f (emptyTable n) ≤ r)
    (hg : Noise.edits g (emptyTable n) ≤ r) (t : ℕ) :
    Coherent.Close (balance f) (balance g) t (8*(t:ℝ)^2*r/2^n) := by
  apply balance_close
  have hu (u : BooleanFunction n) (hh : Noise.edits u (emptyTable n) ≤ r) :
      Noise.edits (n := n+1) (u ∘ rest) (emptyTable (n+1)) ≤ 2*r :=
    (pad_edits u (emptyTable n)).le.trans (Nat.mul_le_mul_left _ hh)
  apply (sparse_pair (hu f hf) (hu g hg) t).mono
  rw [pow_succ (2:ℝ) n]
  push_cast
  exact le_of_eq (by ring)

end Coherent.Quotients.Fusion

end QGCT.Masking
