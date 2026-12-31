module

public import QGCT.Masking.QueryVectorAdjustment

/-!
# One derivative support for all output coordinates
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

/-- Each input derivative of the whole vector is controlled by the
same at most m input wires, uniformly across the output coordinates. -/
def Local (m : ℕ) (F : BitString n → BitString j) :=
  ∀ i : Fin n, ∃ S : Finset (Fin n), #S ≤ m ∧
    ∀ x y : BitString n, (∀ u ∈ S, x u = y u) →
      ∀ t, diff (fun a => F a t) (oneBit i) x = diff (fun a => F a t) (oneBit i) y

variable {F : BitString n → BitString j}

theorem local_all (hn : n≤m) (F : BitString n → BitString j) : Local m F := by
  intro i
  refine ⟨univ,by simpa using hn,fun x y he t => ?_⟩
  rw [show x=y from funext fun u => he u (mem_univ _)]

theorem Local.tree (h : Local m F) (hm : m ≤ n) (t : Fin j) :
    Tree m 1 (fun x => F x t) := by
  apply LocalDerivative.tree _ hm
  intro i
  obtain ⟨S,hs,he⟩ := h i
  exact ⟨S,hs,fun x y hx => he x y hx t⟩

theorem Local.parity (h : Local m F) (hm : m ≤ n) (π : BooleanFunction j)
    (hπ : ∀ x y, π (shift x y) = (π x ^^ π y)) :
    Tree m 1 (π ∘ F) := by
  have hh (i : Fin n) (x : BitString n) :
      diff (π ∘ F) (oneBit i) x = π (fun t => diff (fun a => F a t) (oneBit i) x) := by
    rw [show (fun t => diff (fun a => F a t) (oneBit i) x) =
      shift (F x) (F (shift (oneBit i) x)) by funext;simp [diff,combine,translates,shift,Bool.xor_comm]]
    exact (hπ ..).symm
  apply LocalDerivative.tree _ hm
  intro i
  obtain ⟨S,hs,he⟩ := h i
  exact ⟨S,hs,fun x y hx => (hh i x).trans
    ((congrArg π (funext (he x y hx))).trans (hh i y).symm)⟩

theorem Local.split {G : BitString p → BitString j}
    (hF : Local m F) (hG : Local m G) :
    Local m (fun x t => split_xor (fun a => F a t) (fun a => G a t) x) := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨S,hS,he⟩ := hF i
    have ha : front n p (oneBit (Fin.castAdd p i)) = oneBit i := by
      funext u
      simp [front,oneBit]
    have hb : back n p (oneBit (Fin.castAdd p i)) = origin p := by
      funext u
      simp [back,oneBit,origin,(Fin.castAdd_ne_natAdd i u).symm]
    refine ⟨S.image (Fin.castAdd p),card_image_le.trans hS,fun x y hx t => ?_⟩
    rw [split_diff,ha,hb,split_xor,split_xor,zero_diff,zero_diff]
    rw [he (front n p x) (front n p y) (fun u hu => hx _ (mem_image_of_mem _ hu)) t]
  | right i =>
    obtain ⟨S,hS,he⟩ := hG i
    have ha : front n p (oneBit (Fin.natAdd n i)) = origin n := by
      funext u
      simp [front,oneBit,origin,Fin.castAdd_ne_natAdd]
    have hb : back n p (oneBit (Fin.natAdd n i)) = oneBit i := by
      funext u
      simp [back,oneBit]
    refine ⟨S.image (Fin.natAdd n),card_image_le.trans hS,fun x y hx t => ?_⟩
    rw [split_diff,ha,hb,split_xor,split_xor,zero_diff,zero_diff]
    rw [he (back n p x) (back n p y) (fun u hu => hx _ (mem_image_of_mem _ hu)) t]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
