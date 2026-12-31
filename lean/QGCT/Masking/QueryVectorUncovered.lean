module

public import QGCT.Masking.QueryVectorScalar

/-!
# How missing rows affect the number of independent output wires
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

variable (F G : BitString n → BitString j)

def uncovered := univ.filter fun a => F a ∉ Set.range G

theorem uncovered_le : #(uncovered F G) ≤ 2^n :=
  (card_filter_le ..).trans (by simp [BitString])

theorem uncovered_empty : uncovered F F = ∅ := by
  ext a
  simp [uncovered]

theorem output_count : (coordinates F).ncard ≤ (coordinates G).ncard * 2^#(uncovered F G) := by
  let h : coordinates F → Fin j := fun f => f.property.choose
  have hh (f : coordinates F) : wire F (h f) = f.val := f.property.choose_spec
  let put (f : coordinates F) : coordinates G × (uncovered F G → Bool) :=
    (⟨wire G (h f),⟨h f,rfl⟩⟩,fun x => f.val x.val)
  have hp : Function.Injective put := by
    intro f g he
    have hc : wire G (h f) = wire G (h g) :=
      congrArg (fun z => z.1.val) he
    apply Subtype.ext
    funext x
    by_cases hx : F x ∈ Set.range G
    · obtain ⟨a,ha⟩ := hx
      rw [← hh f,← hh g,wire,wire,← ha]
      exact congrFun hc a
    exact congrFun (congrArg Prod.snd he) ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have ht := Fintype.card_le_of_injective put hp
  simpa only [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_coe] using ht

theorem Synchronous.rows {F G : BitString n → BitString j}
    (h : Synchronous k F G) (hk : 0<k) : uncovered F G = ∅ := by
  obtain ⟨e,he⟩ := h 1 hk (fun _ => origin n)
  apply eq_empty_of_forall_notMem
  intro a ha
  apply (mem_filter.mp ha).2
  exact ⟨e a,by simpa using (he a 0).symm⟩

def occupancy (c : ℕ) : Reader Unit n j c where
  site _ := origin n
  read _ w := decide (¬∀ i, w i ∈ Set.range G)

theorem sum_occupied (c : ℕ) :
    ∑ a : Fin c → BitString n, ∏ i, (if F (a i) ∈ Set.range G then (1:ℝ) else 0) =
      ((2:ℝ)^n-#(uncovered F G))^c := by
  have hh : (∑ x, if F x ∈ Set.range G then (1:ℝ) else 0) =
      2^n-#(uncovered F G) := by
    rw [sum_boole,eq_sub_iff_add_eq]
    have hu := card_filter_add_card_filter_not (s:=univ) (fun a => F a ∈ Set.range G)
    rw [card_univ,show Fintype.card (BitString n) = 2^n by simp [BitString]] at hu
    unfold uncovered
    exact_mod_cast hu
  rw [← Fintype.prod_sum (fun (_: Fin c) x => if F x ∈ Set.range G then (1:ℝ) else 0)]
  simp only [hh,prod_const,card_univ,Fintype.card_fin]

theorem observed_occupied (c : ℕ) :
    (occupancy G c).observed F (sign ∘ (fun x => x ())) =
      2*((2:ℝ)^n-#(uncovered F G))^c - (2^n)^c := by
  have hh (a : Fin c → BitString n) :
      sign ((occupancy G c).row F a ()) = 2*(∏ i, if F (a i) ∈ Set.range G then (1:ℝ) else 0)-1 := by
    simp only [Reader.row,occupancy,Noise.shift_right_zero]
    by_cases h : ∀ i, F (a i) ∈ Set.range G
    · simp only [h,ite_true,prod_const_one]
      norm_num [sign]
    have hn := h
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    rw [prod_eq_zero (mem_univ i) (ite_eq_right hi)]
    simp only [h,not_false_eq_true,decide_true]
    norm_num [sign]
  simp only [Reader.observed,Function.comp_apply,hh,sum_sub_distrib,← mul_sum,sum_occupied,
    sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_one]

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
