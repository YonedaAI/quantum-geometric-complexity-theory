module

public import QGCT.Uniform.Schedule
public import QGCT.Separation.Verifier
public import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
public import CslibFrontier.Computability.Complexity.Classes.Inclusions

/-!
# A universal test for membership in P

One disjoint sequence of ordered pairs classifies every decidable
language at once. Polynomial-time languages have finite disagreement
support. All other decidable languages have arbitrarily late full
intervals of disagreement, in each orientation. The sequence is
nonuniform and its construction uses the set of all decidable
languages outside P. Only the existence theorem is unconditional.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter Turing.MultiTapeTM

namespace QGCT.Uniform

def agree (e : Pairs) (A : Set Word) (n : ℕ) := e (n,false) ∈ A ↔ e (n,true) ∈ A
def oriented (e : Pairs) (A : Set Word) (n : ℕ) := e (n,false) ∈ A ∧ e (n,true) ∉ A

structure Universal where
  pair : Pairs
  quiet : ∀ A ∈ P encBits, ∀ᶠ n in atTop, agree pair A n
  crossing : ∀ A B, IsDecidable A encBits → IsDecidable B encBits → Disjoint A B →
    ¬ Cuts encBits A B → Bursts (fun n => pair (n,false) ∈ A ∧ pair (n,true) ∈ B)

theorem exists_universal : Nonempty Universal := by
  classical
  obtain ⟨b,hb⟩ := (countable_P encBits).exists_eq_range ⟨_,empty_mem_P⟩
  have hb' (i) : b i ∈ P encBits := hb.symm ▸ Set.mem_range_self i
  let S := {z : Set Word × Set Word | IsDecidable z.1 encBits ∧ IsDecidable z.2 encBits ∧
    Disjoint z.1 z.2 ∧ ¬ Cuts encBits z.1 z.2}
  obtain ⟨B,he,hp⟩ := (Set.ssubset_iff_of_subset P_subset_EXP).mp P_ssubset_EXP
  have hd := countable_setOf_isDecidable encBits
  have hc : S.Countable := by
    apply (hd.prod hd).mono
    intro z hz
    exact ⟨hz.1,hz.2.1⟩
  obtain ⟨a,ha⟩ := hc.exists_eq_range
    ⟨(B,Bᶜ),isDecidable_of_mem_EXP he,(isDecidable_of_mem_EXP he).compl,
      disjoint_compl_right,mt cuts_compl.mp hp⟩
  have ha' (i) : a i ∈ S := ha.symm ▸ Set.mem_range_self i
  obtain ⟨e,h⟩ := fresh b hb' (fun n => (a (slot n)).1) (fun n => (a (slot n)).2)
    (fun _ => (ha' _).2.2.1) (fun _ => (ha' _).2.2.2)
  refine ⟨⟨e,?_,?_⟩⟩
  · intro A hA
    rw [hb] at hA
    obtain ⟨i,rfl⟩ := hA
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (h n).2.2 i hn
  intro A B h₁ h₂ hab hn
  have hA : (A,B) ∈ S := ⟨h₁,h₂,hab,hn⟩
  rw [ha] at hA
  obtain ⟨i,hi⟩ := hA
  apply (slot_bursts i).mono
  intro n heq
  have hh := h n
  rw [heq,hi] at hh
  exact ⟨hh.1,hh.2.1⟩

namespace Universal

variable (U : Universal) {A : Set Word}

theorem loud (A : Set Word) (hd : IsDecidable A encBits) (hn : A ∉ P encBits) :
    Bursts (oriented U.pair A) :=
  U.crossing _ _ hd hd.compl disjoint_compl_right (mt cuts_compl.mp hn)

theorem cuts_iff {B : Set Word} (ha : IsDecidable A encBits) (hb : IsDecidable B encBits)
    (hab : Disjoint A B) : ¬ Cuts encBits A B ↔
    Bursts (fun n => U.pair (n,false) ∈ A ∧ U.pair (n,true) ∈ B) := by
  refine ⟨U.crossing A B ha hb hab,?_⟩
  rintro h ⟨D,hd,h₁,h₂⟩
  obtain ⟨n,⟨hx,hy⟩,hxy⟩ := (h.often.and_eventually (U.quiet D hd)).exists
  exact Set.disjoint_left.mp h₂ hy (hxy.mp (h₁ hx))

theorem in_P_iff (hd : IsDecidable A encBits) :
    A ∈ P encBits ↔ ∀ᶠ n in atTop, agree U.pair A n := by
  refine ⟨U.quiet _,fun h => ?_⟩
  by_contra hn
  obtain ⟨n,⟨hx,hy⟩,hxy⟩ := ((U.loud A hd hn).often.and_eventually h).exists
  exact hy (hxy.mp hx)

theorem split_iff (hd : IsDecidable A encBits) :
    A ∉ P encBits ↔ Bursts (oriented U.pair A) := by
  refine ⟨U.loud A hd,fun h hp => ?_⟩
  obtain ⟨n,⟨hx,hy⟩,hxy⟩ := (h.often.and_eventually (U.quiet A hp)).exists
  exact hy (hxy.mp hx)

theorem decidable_np (hA : A ∈ NP encBits) : IsDecidable A encBits :=
  isDecidable_of_mem_EXP (NP_subset_EXP hA)

theorem separation_iff :
    P encBits ≠ NP encBits ↔ ∃ D : Description, Bursts (oriented U.pair D.language) := by
  constructor
  · intro h
    obtain ⟨A,ha,hb⟩ := (Set.ssubset_iff_of_subset P_subset_NP).mp
      ⟨P_subset_NP,fun h' => h (Set.Subset.antisymm P_subset_NP h')⟩
    obtain ⟨D,rfl⟩ := (Description.mem_NP_iff A).mp ha
    exact ⟨D,(U.split_iff (decidable_np ha)).mp hb⟩
  rintro ⟨D,h⟩ he
  exact (U.split_iff (decidable_np D.in_NP)).mpr h (he.symm ▸ D.in_NP)

theorem exponential_control :
    ∃ A ∈ EXP encBits, Bursts (oriented U.pair A) := by
  obtain ⟨B,he,hp⟩ := (Set.ssubset_iff_of_subset P_subset_EXP).mp P_ssubset_EXP
  exact ⟨B,he,U.loud B (isDecidable_of_mem_EXP he) hp⟩

end Universal

end QGCT.Uniform
