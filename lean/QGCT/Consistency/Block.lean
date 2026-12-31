module

public import QGCT.Consistency.Semantics

/-!
# Three observations for one fixed test

The raw answers violate the disjunction law or one of the two
terminal equations. Calibrating the last two observations produces
a genuine two-child violation. The observation blocks for distinct
ordered pairs of addresses are pairwise disjoint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split

namespace Frame

variable {w : Word} {i l : Name d} {a' : Position d} {R : Finset (Name d)}
  {h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {N : MultiTapeNTM k Bool Q}

def block (p : ℕ) (i l : Name d) := [entry top p i l,entry yes p i l,entry no p i l]

theorem block_suffix (hx : x ∈ block p i l) : ∃ w : Word, x = w ++ sample p i l := by
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem block_disjoint {i' l' : Name d} (hne : (i,l) ≠ (i',l')) :
    List.Disjoint (block p i l) (block p i' l') := by
  intro x hx hy
  obtain ⟨w,hw⟩ := block_suffix hx
  obtain ⟨w',hw'⟩ := block_suffix hy
  have hh := rest_injective (List.append_inj_right' (hw.symm.trans hw')
    (by rw [sample_length,sample_length]))
  exact hne (Prod.ext hh.1 hh.2)

theorem block_distinct (p : ℕ) (i l : Name d) : (block p i l).Nodup := by
  have h := pair p i l
  have hn := (h.1.length).ne'
  have hm := (h.2.1.length).ne'
  have h₁ : entry top p i l ≠ entry yes p i l := fun he => hn (congrArg List.length he)
  have h₂ : entry top p i l ≠ entry no p i l := fun he => hm (congrArg List.length he)
  simp [block,h₁,h₂,siblings p i l]

theorem block_sizes (p : ℕ) (i l : Name d) :
    (entry top p i l).length = 80+span d p ∧ (entry yes p i l).length = 54+span d p ∧
    (entry no p i l).length = 54+span d p := by
  simp [top_size,yes_size,no_size]

theorem block_width (hx : x ∈ block p i l) :
    encCNF (formula x) = x ∧ ∀ C ∈ formula x, C ≠ [] ∧ C.length ≤ 2 := by
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl <;> refine ⟨canonical_entry _ _ _ _,?_⟩
  all_goals
    intro C hc
    simp only [top,yes,no,decode_entry,rest,lock,pad,atom,List.mem_append,List.mem_cons,
      List.mem_replicate,List.not_mem_nil,or_false] at hc
    rcases hc with (rfl|rfl)|((rfl|⟨_,rfl⟩)|rfl) <;> simp [tag]

def audit (f : Word → Bool) (p : ℕ) (i l : Name d) :=
  conflict (entry top p i l) (entry yes p i l) (entry no p i l)
    (f (entry top p i l)) (leaf (entry yes p i l)) (leaf (entry no p i l))

theorem audit_iff (f : Word → Bool) (p : ℕ) (hd : 2 ≤ d) (i l : Name d) :
    audit f p i l = true ↔ ¬ (f (entry top p i l) = true ↔ i ≠ l) := by
  simp [audit,conflict,splits_iff,pair p i l,thin_iff,not_thin,no_leaf,yes_leaf p hd]
  cases f (entry top p i l) <;> simp

theorem raw (f : Word → Bool) (ha : audit f p i l = true) :
    ∃ x ∈ block p i l, ∃ y ∈ block p i l, ∃ z ∈ block p i l,
      conflict x y z (f x) (f y) (f z) = true := by
  by_cases hy : f (entry yes p i l) = leaf (entry yes p i l)
  · by_cases hz : f (entry no p i l) = leaf (entry no p i l)
    · exact ⟨entry top p i l,by simp [block],entry yes p i l,by simp [block],
        entry no p i l,by simp [block],by rw [hy,hz]; exact ha⟩
    exact ⟨entry no p i l,by simp [block],entry no p i l,by simp [block],entry no p i l,
      by simp [block],(conflict_iff _ _ _ _).mpr (Or.inl
        ⟨rfl,rfl,no_thin p i l,fun he => hz (Bool.eq_iff_iff.mpr he)⟩)⟩
  exact ⟨entry yes p i l,by simp [block],entry yes p i l,by simp [block],entry yes p i l,
    by simp [block],(conflict_iff _ _ _ _).mpr (Or.inl
      ⟨rfl,rfl,yes_thin p i l,fun he => hy (Bool.eq_iff_iff.mpr he)⟩)⟩


end Frame

end QGCT.Consistency
