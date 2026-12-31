module

public import QGCT.Quantum.BridgeCharge

/-!
# Concentrating a collection of bounded local demands

Color vertices by their residues modulo r and choose the most
frequent tuple of colors. An entire set of t vertices specified by a
demand lies in the union of t small color classes. The same method
works for demands with coincident endpoints.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch

namespace QGCT.Quantum.Bridge

variable {m r t : ℕ} {I : Type} [DecidableEq I]

theorem ordered_cut (S : Finset I) (f : I → ℕ) (hf : Set.InjOn f ↑S) (k : ℕ) (hk : k ≤ S.card) :
    ∃ A ⊆ S, A.card = k ∧ ∀ a ∈ A, ∀ b ∈ S \ A, f a < f b := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    obtain ⟨i,hi,hmin⟩ := exists_min_image S f (card_pos.mp (by omega))
    obtain ⟨A,hA,ha,he⟩ := ih (S.erase i) (hf.mono (erase_subset _ _))
      (by rw [card_erase_of_mem hi];omega)
    have hn : i ∉ A := fun h => (notMem_erase _ _) (hA h)
    refine ⟨insert i A,insert_subset hi (hA.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hn,ha],?_⟩
    intro a ha' b hb'
    obtain ⟨hb,hb''⟩ := mem_sdiff.mp hb'
    simp only [mem_insert,not_or] at hb''
    rcases mem_insert.mp ha' with rfl | ha'
    · exact lt_of_le_of_ne (hmin b hb) (fun h => hb''.1 (hf hb hi h.symm))
    exact he _ ha' _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hb''.1,hb⟩,hb''.2⟩)

def shade (hr : 0 < r) (i : Fin m) : Fin r := ⟨i.val % r,Nat.mod_lt _ hr⟩

private lemma shade_bound (hr : 0 < r) (j : Fin r) :
    (univ.filter fun i : Fin m => shade hr i = j).card ≤ m/r+1 := by
  let f (i : Fin m) : Fin (m/r+1) :=
    ⟨i.val/r,Nat.lt_succ_iff.mpr (Nat.div_le_div_right i.isLt.le)⟩
  let U := univ.filter fun i : Fin m => shade hr i = j
  have h : Set.InjOn f ↑U := by
    intro a ha b hb he
    have hm : a.val % r = b.val % r := congrArg Fin.val
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
    have hd : a.val/r = b.val/r := congrArg Fin.val he
    apply Fin.ext
    rw [← Nat.mod_add_div a.val r,← Nat.mod_add_div b.val r,hm,hd]
  rw [← card_image_of_injOn h]
  exact (card_le_univ _).trans_eq (Fintype.card_fin _)

omit [DecidableEq I] in
theorem concentrate (S : Finset I) (f : I → Fin t → Fin m) (hr : 0 < r) :
    ∃ A ⊆ S, S.card ≤ r^t*A.card ∧ ∃ B : Finset (Fin m),
      r*B.card ≤ t*(m+r) ∧ ∀ i ∈ A, ∀ j, f i j ∈ B := by
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  let c (i : I) (j : Fin t) := shade hr (f i j)
  let F (x : Fin t → Fin r) := S.filter (fun i => c i = x)
  obtain ⟨x,_,hx⟩ := exists_max_image univ (fun x => (F x).card) univ_nonempty
  have hcard : S.card ≤ r^t*(F x).card := by
    calc
      _ = ∑ y, (F y).card := card_eq_sum_card_fiberwise (f:=c) (fun _ _ => mem_univ _)
      _ ≤ ∑ _ : Fin t → Fin r, (F x).card := sum_le_sum hx
      _ = _ := by simp
  let U (j : Fin t) := univ.filter (fun i : Fin m => shade hr i = x j)
  refine ⟨F x,filter_subset _ _,hcard,univ.biUnion U,?_,?_⟩
  · have hc : (univ.biUnion U).card ≤ t*(m/r+1) :=
      (card_biUnion_le).trans ((sum_le_sum (fun j _ => shade_bound (m:=m) hr (x j))).trans_eq
        (by simp))
    have hh : r*(m/r+1) ≤ m+r := by
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le m r) _
    exact (Nat.mul_le_mul_left _ hc).trans (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hh)
  intro i hi j
  exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,congrFun (mem_filter.mp hi).2 j⟩⟩

theorem cluster (S : Finset (Fin (m*m))) (hr : 0 < r) :
    ∃ A ⊆ S, S.card ≤ r^2*A.card ∧ ∃ B : Finset (Fin m),
      r*B.card ≤ 2*(m+r) ∧ A ⊆ Shield.internal B := by
  let f (i : Fin (m*m)) : Fin 2 → Fin m :=
    ![(finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2]
  obtain ⟨A,ha,hc,B,hb,h⟩ := concentrate S f hr
  refine ⟨A,ha,hc,B,hb,?_⟩
  intro i hi
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
  apply Shield.internal_iff.mpr
  exact ⟨by simpa only [f,Equiv.symm_apply_apply,Matrix.cons_val_zero] using h _ hi 0,
    by simpa only [f,Equiv.symm_apply_apply,Matrix.cons_val_one,Matrix.cons_val_zero] using h _ hi 1⟩

end QGCT.Quantum.Bridge
