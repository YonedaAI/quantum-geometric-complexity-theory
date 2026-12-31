module

public import QGCT.Catalog.SATHardLaw

/-!
# Counting independent fair bits on adaptive paths

Reading distinct addresses in a random table has the same law as
making fresh fair flips. The queried list may depend on earlier
answers. Only the set of addresses on the specified path matters.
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

namespace Coins

abbrev Addr := ℕ × ℕ

variable {D A : Finset Addr} {l : List Addr} {c : List Bool}

def expand (σ : D → Bool) (i : Addr) := if h : i ∈ D then σ ⟨i,h⟩ else false

def prescribe (τ : Addr → Bool) (A D : Finset Addr) (σ : ↥(D \ A) → Bool) : D → Bool :=
  fun i => if h : i.val ∈ A then τ i else σ ⟨i,mem_sdiff.mpr ⟨i.property,h⟩⟩

def freeBits (τ : Addr → Bool) (h : A ⊆ D) :
    (↥(D \ A) → Bool) ≃ {σ : D → Bool // ∀ i ∈ A, expand σ i = τ i} where
  toFun σ := ⟨prescribe τ A D σ,fun i hi => by simp [expand,prescribe,h hi,hi]⟩
  invFun σ := fun i => σ.val ⟨i,(mem_sdiff.mp i.property).1⟩
  left_inv σ := funext fun i => by simp [prescribe,(mem_sdiff.mp i.property).2]
  right_inv σ := by
    apply Subtype.ext
    funext i
    by_cases hi : i.val ∈ A
    · simpa [prescribe,hi,expand,i.property] using (σ.property i hi).symm
    · simp [prescribe,hi]

theorem assign (hn : l.Nodup) (he : l.length = c.length) :
    ∃ τ : Addr → Bool, l.map τ = c := by
  induction l generalizing c with
  | nil => exact ⟨fun _ => false, by cases c <;> simp_all⟩
  | cons i l ih =>
    cases c with
    | nil => simp at he
    | cons a c =>
      obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
      obtain ⟨τ,ht⟩ := ih hn (by simpa using he)
      refine ⟨fun j => if j = i then a else τ j,?_⟩
      simp only [List.map_cons,ite_true,List.cons.injEq,true_and]
      exact (List.map_congr_left fun j hj => ite_eq_right (by rintro rfl; contradiction)).trans ht

theorem table_card (hn : l.Nodup) (he : l.length = c.length) (hd : l.toFinset ⊆ D) :
    #{σ : D → Bool | l.map (expand σ) = c} = 2^(D.card - c.length) := by
  obtain ⟨τ,rfl⟩ := assign hn he
  have hu := Fintype.card_congr (freeBits τ hd)
  rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,card_sdiff_of_subset hd,
    List.toFinset_card_of_nodup hn,Fintype.card_subtype] at hu
  simpa only [List.map_inj_left,List.mem_toFinset,List.length_map] using hu.symm


end Coins

end QGCT.Catalog.Split
