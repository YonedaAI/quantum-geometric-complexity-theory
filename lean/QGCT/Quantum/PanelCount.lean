module

public import QGCT.Quantum.PanelAdder

/-!
# Counting bits with a linear number of gates

A full adder removes two bits from the low position and stores one
carry of double weight. Recursing on all carries computes a single
binary representation reusable across all threshold comparisons.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Panel

variable {n : ℕ} {s : Set (BooleanFunction n)}
  {f g h : BooleanFunction n} {l : List (BooleanFunction n)}

theorem halve (hl : pool l ⊆ s) :
    ∃ (p : BooleanFunction n) (w : List (BooleanFunction n)), w.length ≤ l.length/2 ∧
      (∀ x, total l x = (p x).toNat+2*total w x) ∧
      Synthesis interpretation s (pool (p::w)) (12*(l.length/2)+1) := by
  induction l using WellFounded.induction (measure List.length).wf generalizing s with
  | h l ih =>
    match l with
    | [] =>
      refine ⟨fun _ => false,[],by simp,fun _ => rfl,?_⟩
      simpa using (Synthesis.const (n:=n) (s:=s) false)
    | [a] =>
      refine ⟨a,[],by simp,?_,(Synthesis.of_subset hl).mono Set.Subset.rfl Set.Subset.rfl
        (Nat.zero_le _)⟩
      intro x
      simp [total]
    | [a,b] =>
      obtain ⟨ha,h⟩ := split hl
      have hb := (split h).1
      refine ⟨plus a b,[fun x => a x && b x],by simp,?_,?_⟩
      · intro x
        simpa [total] using add_two (f:=a) (g:=b) x
      have hh : Synthesis interpretation s {fun x => a x && b x} 1 :=
        (Synthesis.of_mem ha).and (Synthesis.of_mem hb)
      apply ((plus_cost ha hb).union hh).mono Set.Subset.rfl _ (by simp)
      intro q h
      simpa only [pool,List.mem_cons,List.not_mem_nil,or_false,Set.mem_ofPred_eq,
        Set.mem_union,Set.mem_singleton_iff] using h
    | a::b::c::t =>
      obtain ⟨ha,hb'⟩ := split hl
      obtain ⟨hb,hc'⟩ := split hb'
      obtain ⟨hc,ht⟩ := split hc'
      have hs : pool (plus (plus a b) c::t) ⊆ s ∪ {plus (plus a b) c,carry a b c} := by
        rw [pool_cons,Set.insert_subset_iff]
        exact ⟨Or.inr (Or.inl rfl),ht.trans Set.subset_union_left⟩
      obtain ⟨p,w,hw,he,hd⟩ := ih _ (show (plus (plus a b) c::t).length <
        (a::b::c::t).length by simp) hs
      refine ⟨p,carry a b c::w,?_,?_,?_⟩
      · simp only [List.length_cons] at hw ⊢
        omega
      · intro x
        have hv := he x
        have hh := add_three (f:=a) (g:=b) (h:=c) x
        simp only [total] at hv ⊢
        omega
      apply ((adder ha hb hc).comp hd).mono Set.Subset.rfl
      · rw [pool_cons,pool_cons,pool_cons]
        intro q hq
        rcases hq with hq|hq
        · exact Or.inr (Or.inl hq)
        rcases hq with hq|hq
        · exact Or.inl (Or.inr hq)
        exact Or.inr (Or.inr hq)
      simp only [List.length_cons]
      omega

theorem encode (hl : pool l ⊆ s) :
    ∃ bits : List (BooleanFunction n), 2^bits.length ≤ max 1 (2*l.length) ∧
      (∀ x, value bits x = total l x) ∧
      Synthesis interpretation s (pool bits) (13*l.length) := by
  induction l using WellFounded.induction (measure List.length).wf generalizing s with
  | h l ih =>
    by_cases he : l.length = 0
    · rw [List.length_eq_zero_iff.mp he]
      exact ⟨[],by simp,fun _ => rfl,Synthesis.of_subset (by simp)⟩
    obtain ⟨p,w,hw,hv,hd⟩ := halve hl
    obtain ⟨bits,hb,hc,hs⟩ := ih w (show w.length < l.length by omega)
      (show pool w ⊆ s ∪ pool (p::w) by
        rw [pool_cons]
        exact (Set.subset_insert _ _).trans Set.subset_union_right)
    refine ⟨p::bits,?_,?_,?_⟩
    · rw [List.length_cons,pow_succ]
      omega
    · intro x
      rw [value,hc,hv]
    apply (hd.comp hs).mono Set.Subset.rfl
    · rw [pool_cons,pool_cons]
      exact Set.insert_subset_iff.mpr ⟨Or.inl (Or.inl rfl),Set.subset_union_right⟩
    omega

end QGCT.Quantum.Panel
