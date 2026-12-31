module

public import QGCT.Catalog.SATMass

/-!
# Simultaneous diagonal coverage forces false negative answers

A candidate can reject some negative panel entries and also fail
on positive ones. Every two addresses counted together here have a
single candidate rejecting both diagonal words and both switched
positive words. No soundness assumption is made.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Errors

variable {I : Type*} (L : I → Set (List Bool)) {A : Finset (Name d)}

def Clash (p b : ℕ) (i j : Name d) :=
  ∃ a, Cheap (L a) (span d p) b ∧
    sample p i i ∉ L a ∧ sample p j j ∉ L a ∧
    sample p i j ∉ L a ∧ sample p j i ∉ L a

theorem exchange {i j : Name d} (h : Clash L p b i j) : Clash L p b j i := by
  obtain ⟨a,h₁,h₂,h₃,h₄,h₅⟩ := h
  exact ⟨a,h₁,h₃,h₂,h₅,h₄⟩

def Reached (p b : ℕ) (A : Finset (Name d)) :=
  ∀ i ∈ A, ∃ a, Cheap (L a) (span d p) b ∧ sample p i i ∉ L a

theorem reached_iff : Reached L p b A ↔ ∀ i ∈ A, Clash L p b i i := by
  unfold Reached Clash
  simp

def part (p b : ℕ) (A : Finset (Name d)) (a : I) :=
  A.filter (fun i => Cheap (L a) (span d p) b ∧ sample p i i ∉ L a)

theorem limited (a : I) (H : Avoids (Clash L p b) A) (hb : b < 8*(h*(h-1))) :
    (part L p b A a).card < 2^h := by
  by_contra! hn
  obtain ⟨i,hi⟩ := card_pos.mp ((Nat.two_pow_pos _).trans_le hn)
  obtain ⟨_,ha,_⟩ := mem_filter.mp hi
  have he := ha
  obtain ⟨k,Q,hQ,M,T,S,hM,hc⟩ := he
  have hr : Rejects M p T S (part L p b A a) := by
    constructor
    · intro j hj
      have hv := (mem_filter.mp hj).2.2
      simpa [MultiTapeTM.indicator,hv] using hM _ (sample_length p j j)
    intro j hj u hu h₁ h₂
    have hm (x y : Name d) (hxy : M.Computes (sample p x y) [false]) :
        sample p x y ∉ L a := by
      intro hx
      have ho := (hM _ (sample_length p x y)).1.unique hxy
      simp [MultiTapeTM.indicator,hx] at ho
    obtain ⟨hj',_,hnj⟩ := mem_filter.mp hj
    obtain ⟨hu',_,hnu⟩ := mem_filter.mp hu
    exact H j hj' u hu' ⟨a,ha,hnj,hnu,hm _ _ h₁,hm _ _ h₂⟩
  exact hb.not_ge ((hr.product hn).trans hc)

variable [Fintype I]

theorem independent (hs : Reached L p b A) (hb : b < 8*(h*(h-1)))
    (B : Finset (Name d)) (hB : B ⊆ A) (H : Avoids (Clash L p b) B) :
    B.card ≤ Fintype.card I * (2^h-1) := by
  have hu : B ⊆ univ.biUnion (part L p b B) := by
    intro i hi
    obtain ⟨a,h₁,h₂⟩ := hs i (hB hi)
    exact mem_biUnion.mpr ⟨a,mem_univ _,mem_filter.mpr ⟨hi,h₁,h₂⟩⟩
  refine (card_le_card hu).trans (card_biUnion_le.trans ?_)
  rw [← card_univ,← smul_eq_mul,← sum_const]
  exact sum_le_sum (fun a _ => Nat.le_sub_one_of_lt (limited L a H hb))

theorem pressure (w : Name d → ℕ) (hs : Reached L p b A) (hb : b < 8*(h*(h-1))) :
    (mass w A)^2 ≤ (Fintype.card I * (2^h-1)) * energy (Clash L p b) w A :=
  weighted _ w (exchange L) ((reached_iff L).mp hs) (independent L hs hb)

end Errors

end QGCT.Catalog.Split
