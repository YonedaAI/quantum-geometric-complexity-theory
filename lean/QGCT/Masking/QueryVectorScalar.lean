module

public import QGCT.Masking.QueryVectorPool

/-!
# Extracting the scalar measurements on each output wire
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

variable {I : Type*} {c t : ℕ} {F G : BitString n → BitString j}

variable {x y δ : ℝ}
open Cycles (Policy)

def parity : ∀ d, BitString d → Bool
  | 0, _ => false
  | d+1, f => f 0 ^^ parity d (fun i => f i.succ)

theorem parity_sign (u : BitString d) : sign (parity d u) = ∏ i, sign (u i) := by
  induction d with
  | zero => simp [parity,sign]
  | succ d ih => rw [parity,Tagged.sign_xor,ih,Fin.prod_univ_succ]

def channel (n c : ℕ) (i : Fin j) : Reader (BitString n) n j c where
  site := id
  read _ w := parity c (fun t => w t i)

def wire (F : BitString n → BitString j) (i : Fin j) : BooleanFunction n := fun x => F x i

theorem channel_row (i : Fin j) (a : Fin c → BitString n) :
    (channel n c i).row F a = Cycles.row (wire F i) c a := by
  funext z
  apply Tagged.sign_injective
  rw [Cycles.row_sign,Reader.row,channel]
  exact parity_sign _

def parity_at (xs : Fin d → BitString n) (f : BooleanFunction n) := parity d (f ∘ xs)

theorem channel_parity (i : Fin j) (xs : Fin d → BitString n) (c : ℕ) :
    (channel n c i).observed F (sign ∘ parity_at xs) = moment (wire F i) xs ^ c := by
  simp only [Reader.observed,Function.comp_apply,channel_row,parity_at,parity_sign]
  exact Cycles.row_moment ..

theorem channel_outcome (i : Fin j) (P : Policy n d) (y : BitString d) (c : ℕ) :
    (channel n c i).observed F (path P y) = P.count (wire F i) c y := by
  apply sum_congr rfl
  intro a _
  rw [channel_row]
  have he : P.consistent (Cycles.row (wire F i) c a) y ↔ Cycles.outcomes (wire F i) c (P.addr y) a = y :=
    funext_iff.symm
  simp only [path,he]

theorem channel_tv (i : Fin j) (P : Policy n d) (c : ℕ) :
    tv (channel n c i) P F G = P.tv (wire F i) (wire G i) c := by
  simp only [tv,channel_outcome,Policy.tv]

theorem channel_effect (i : Fin j) (E : Experiment n t) (c : ℕ) :
    (channel n c i).observed F E.accept = Cycles.observed E (wire F i) c := by
  simp only [Reader.observed,channel_row,Cycles.observed]

theorem Synchronous.wire (hh : Synchronous k F G) (i : Fin j) :
    Agreement (wire F i) (wire G i) k := by
  intro d hd xs
  obtain ⟨e,he⟩ := hh d hd xs
  exact Fintype.sum_equiv e _ _ fun a =>
    prod_congr rfl fun t _ => congrArg sign (congrFun (he a t) i)

theorem Comparison.scalar (hh : Comparison k x ε y δ F G) (i : Fin j) :
    Tested x ε (wire F i) (wire G i) := by
  constructor
  · intro c d he xs
    have hl : (#(univ.image xs):ℝ) ≤ d := by
      exact_mod_cast (card_image_le (s:=univ) (f:=xs)).trans (by simp : #(@univ (Fin d) _) ≤ d)
    have ht : 2*c*(#(univ.image xs):ℝ)*1 ≤ x := by rw [mul_one];exact le_trans (by gcongr) he
    have hs : (channel n c i).Supports (univ.image xs) (parity_at xs) :=
      fun f g h => congrArg (parity d) (funext fun u => h (xs u) (mem_image_of_mem _ (mem_univ u)))
    simpa only [channel_parity,pow_one] using
      hh.powers _ c 1 (channel n c i) (univ.image xs) (by simpa only [Nat.cast_one] using ht) _ hs
  · intro c d P hp
    rw [← channel_tv]
    exact hh.policy _ _ _ _ P (by simpa [sites,channel] using hp)
  intro c t E L hb hp
  simpa only [channel_effect] using hh.effect n c t (channel n c i) E L hb hp

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
