module

public import QGCT.Masking.QueryVectorConflicts

/-!
# An ordered family simultaneously avoiding every earlier scalar and linear conflict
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

variable {K : Type*} [Field K] {r : ℕ} {φ : BitString j → BitString n}
    {F G : BitString n → BitString j} {U V : Payload j} {J : Encoder n j}

variable {T : Fin (m+1) → Payload j} {a b : Fin (m+1)}

/-- The zero index always receives the blank payload and hence the cheap
reference table. The other parameters have no prescribed algebraic structure. -/
structure Ladder (φ : BitString j → BitString n) (k r : ℕ) (T : Fin (m+1) → Payload j) : Prop where
  first : T 0 = blank j j
  next : ∀ a b, b<a → Clear φ k r (T a) (T b) ∧ Strong φ k r (T a) (T b)

theorem ladder (φ : BitString j → BitString n) (hj : 0<j)
    (hr : r≤2^j) (hl : 2^j≤2^l*r)
    (hb : d + conflictCost n j k + (l+2)*r < 2^j)
    (hm : m≤2^d) : ∃ T : Fin (m+1) → Payload j, Ladder φ k r T := by
  induction m with
  | zero =>
    exact ⟨fun _ => blank j j,rfl,fun _ _ h => by omega⟩
  | succ m ih =>
    obtain ⟨T,hT⟩ := ih (by omega)
    obtain ⟨U,hU⟩ := next_payload φ hj hr hl hb hm T
    refine ⟨Fin.snoc (α:=fun _ => Payload j) T U,?_,?_⟩
    · change Fin.snoc (α:=fun _ => Payload j) T U (Fin.castSucc (0 : Fin (m+1))) = _
      rw [Fin.snoc_castSucc,hT.first]
    intro a b he
    cases b using Fin.lastCases with
    | last => exact ((Fin.le_last a).not_gt he).elim
    | cast b =>
      cases a using Fin.lastCases with
      | last => simpa only [Fin.snoc_last,Fin.snoc_castSucc] using hU b
      | cast a =>
        simpa only [Fin.snoc_castSucc] using hT.next a b (by simpa using he)

theorem Ladder.xor (h : Ladder φ k r T) (hφ : Function.Injective φ) (he : a≠b) :
    Protected φ (decoders j (2^(j-1)) k) k r (add (T a) (T b)) := by
  rcases he.lt_or_gt with e|e
  · rw [show add (T a) (T b) = add (T b) (T a) from funext fun _ => shift_comm _ _]
    exact (h.next _ _ e).2.xor hφ
  exact (h.next _ _ e).2.xor hφ

theorem Ladder.single (h : Ladder φ k r T) (hφ : Function.Injective φ) (ha : 0<a) :
    Protected φ (decoders j (2^(j-1)) k) k r (T a) := by
  have hh := h.xor hφ ha.ne'
  rwa [h.first,show add (T a) (blank j j) = T a from by
    funext x i;simp [add,shift,blank,origin]] at hh

theorem Ladder.gap (h : Ladder φ k r T) (hφ : Function.Injective φ)
    (hj : 0<j) (hk : 6*(j+1)≤k) (he : a≠b) (i : Fin j) :
    r < Noise.edits (fun x => T a x i) (fun x => T b x i) := by
  have hp := Component.coord i
  have hh := (h.xor hφ he).weight hφ (hp.mem hj le_rfl hk) (by omega)
  have hu (x y : Bool) : (y ^^ x) = true ↔ x≠y := by cases x <;> cases y <;> decide
  simpa only [Noise.weight,Noise.edits,Function.comp_apply,add,shift,hu] using hh

theorem Ladder.injective (h : Ladder φ k r T) (hφ : Function.Injective φ)
    (hj : 0<j) (hk : 6*(j+1)≤k) : Function.Injective T := by
  intro a b hab
  by_contra he
  have hh := h.gap hφ hj hk he ⟨0,hj⟩
  simp [hab,Noise.edits] at hh

theorem Ladder.packing (h : Ladder φ k r T) (hφ : Function.Injective φ)
    (hj : 0<j) (hk : 6*(j+1)≤k) {t : ℕ} (ht : 2*t≤r) :
    (m+1) * (2^j).choose t ≤ 2^(2^j) := by
  let f (a) (x) := T a x ⟨0,hj⟩
  let S (x) := sphere (f x) t
  have hd : (Set.univ : Set (Fin (m+1))).PairwiseDisjoint S := by
    intro x _ y _ he
    apply disjoint_left.mpr
    intro g hx hy
    apply (ht.trans_lt (h.gap hφ hj hk he ⟨0,hj⟩)).not_ge
    apply (distance_triangle _ _ g).trans
    rw [(mem_filter.mp hx).2,(mem_filter.mp hy).2,two_mul]
  have hu := card_le_univ (univ.biUnion S)
  rw [card_biUnion (by simpa using hd)] at hu
  simpa [S,sphere_card,BooleanFunction,BitString] using hu

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
