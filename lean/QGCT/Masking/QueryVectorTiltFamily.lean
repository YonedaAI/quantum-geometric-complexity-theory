module

public import QGCT.Masking.QueryVectorTiltCount

/-!
# Keeping a common exterior while excluding every test against earlier entries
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

namespace Tilt

variable {u t : ℕ}

variable {M : Finset (BitString j)} {I : Type*}
    {B : Payload j → I → BitString j → BitString j → Prop}
    {T : Fin (m+1) → Payload j}

def freeze (M : Finset (BitString j)) (U : Payload j) : Payload j :=
  fun x => if x ∈ M then U x else origin j

theorem miss_freeze (P : BitString j → BitString j → Prop) (U : Payload j) :
    miss M P (freeze M U) = miss M P U := by
  unfold miss
  apply congrArg Finset.card
  apply filter_congr
  intro x hx
  simp [freeze,hx]

theorem advance [Fintype I] (hj : 0<j) (hm : #M = span t u) (hB : ∀ V i, Half (B V i))
    (hI : m * Fintype.card I < 2^u) (T : Fin m → Payload j) :
    ∃ U : Payload j, (∀ x ∉ M, U x = origin j) ∧
      ∀ a i, radius t u < miss M (B (T a) i) U := by
  let F := fun p : Fin m × I => ball M (B (T p.1) p.2) t u
  have hs : #(univ.biUnion F) < #(univ : Finset (Payload j)) := by
    refine Nat.lt_of_mul_lt_mul_right (a:=2^u) ?_
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ card_biUnion_le)
    rw [sum_mul]
    apply lt_of_le_of_lt (sum_le_sum fun p _ => ball_count hj hm (hB (T p.1) p.2))
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Fintype.card_fin,card_univ,mul_comm _ (2^u)]
    exact Nat.mul_lt_mul_of_pos_right hI Fintype.card_pos
  obtain ⟨U,_,hU⟩ := exists_mem_notMem_of_card_lt_card hs
  refine ⟨freeze M U,fun x hx => by simp [freeze,hx],fun a i => ?_⟩
  rw [miss_freeze]
  exact lt_of_not_ge fun he => hU (mem_biUnion.mpr
    ⟨(a,i),mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩)

structure Selected (M : Finset (BitString j)) (t u : ℕ)
    (B : Payload j → I → BitString j → BitString j → Prop)
    (T : Fin (m+1) → Payload j) : Prop where
  first : T 0 = blank j j
  outside : ∀ a x, x ∉ M → T a x = origin j
  lower : ∀ a b, b<a → ∀ i, radius t u < miss M (B (T b) i) (T a)

theorem choose_many [Fintype I] (hj : 0<j) (hm : #M = span t u) (hB : ∀ V i, Half (B V i))
    (hI : m * Fintype.card I < 2^u) :
    ∃ T : Fin (m+1) → Payload j, Selected M t u B T := by
  induction m with
  | zero =>
    exact ⟨fun _ => blank j j,rfl,fun _ _ _ => rfl,fun _ _ h => by omega⟩
  | succ m ih =>
    obtain ⟨T,hT⟩ := ih ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans_lt hI)
    obtain ⟨U,hU,hV⟩ := advance hj hm hB hI T
    let Z := Fin.snoc (α:=fun _ => Payload j) T U
    refine ⟨Z,?_,?_,?_⟩
    · change Fin.snoc (α:=fun _ => Payload j) T U (Fin.castSucc (0 : Fin (m+1))) = _
      rw [Fin.snoc_castSucc,hT.first]
    · intro a x hx
      cases a using Fin.lastCases with
      | last => simpa [Z] using hU x hx
      | cast a => simpa [Z] using hT.outside a x hx
    intro a b h
    cases b using Fin.lastCases with
    | last => exact ((Fin.le_last a).not_gt h).elim
    | cast b =>
      cases a using Fin.lastCases with
      | last => simpa [Z] using hV b
      | cast a =>
        have ht : b<a := by simpa using h
        simpa [Z] using hT.lower a b ht


end Tilt

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
