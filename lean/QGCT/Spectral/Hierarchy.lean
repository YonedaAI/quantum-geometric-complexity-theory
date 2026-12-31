module

public import QGCT.Comparison.Decay
public import QGCT.Spectral.Truncation

/-!
# Every leading determinant tests one exact comparison level
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter
open Turing Turing.MultiTapeTM Cslib.Complexity.Ladner Cslib.Complexity.RecursiveCore
open QGCT.Uniform QGCT.Uniform.Level
open scoped Classical

open QGCT.Spectral
open scoped Topology

namespace QGCT.Comparison

theorem data (s : Bool) (i : ℕ) : Data mass (sample s i) :=
  ⟨(fun j => (mass_pos j).le),normalized.summable,(fun _ => freq_nonneg _),
    (fun _ => (freq_lt _).le)⟩

def minor (s : Bool) (i d : ℕ) (p : ℕ → ℝ) :=
  (hankel p (sample s i) (d+1)).det

variable {s : Bool} {A : Set Word} {i d : ℕ}

theorem Decides.open_level (hi : Decides i A) (hd : d ∈ band s i) :
    0 < minor s i d mass ∧ ∀ᶠ M in atTop, 0 < minor s i d (cut M) := by
  let z : Fin (d+1) → ℝ := fun r => frequency r.val
  have hz : Function.Injective z := ordered.injective.comp Fin.val_injective
  have hp (r : Fin (d+1)) : ∃ j, sample s i j = z r := by
    obtain ⟨w,hw⟩ := hi.initial hd (show r.val ≤ d by omega)
    exact ⟨index w,by rw [sample,word_index,hw]⟩
  obtain ⟨h,h'⟩ := (data s i).witness hz hp
  exact ⟨h.det_pos,h'.mono fun _ hM => hM.det_pos⟩

theorem Decides.closed_level (hi : Decides i A) (hd : d ∉ band s i)
    {p : ℕ → ℝ} (hp : Data p (sample s i)) : minor s i d p = 0 := by
  have hn : d ≠ 0 := fun he => hd (he.symm ▸ zero_mem s i)
  let z : Fin (d+1) → ℝ := fun r => frequency (r.val % d)
  have hz : ¬Function.Injective z := by
    intro he
    have h : z (Fin.last d) = z 0 := by simp [z]
    exact hn (congrArg Fin.val (he h))
  apply hp.singular hz
  intro j _
  have hj : level s i (word j) < d :=
    lt_of_not_ge (fun h => hd (hi.initial (Set.mem_range_self _ ) h))
  exact ⟨⟨_,Nat.lt_succ_of_lt hj⟩, by simp [z,sample,Nat.mod_eq_of_lt hj]⟩

theorem Decides.test (hi : Decides i A) (s : Bool) (d : ℕ) :
    d ∈ band s i ↔ 0 < minor s i d mass := by
  refine ⟨fun h => (hi.open_level h).1,fun h => ?_⟩
  by_contra hd
  exact h.ne' (hi.closed_level hd (data _ _))

theorem Decides.finite_test (hi : Decides i A) (s : Bool) (d : ℕ) :
    d ∈ band s i ↔ ∃ M, 0 < minor s i d (cut M) := by
  refine ⟨fun h => (hi.open_level h).2.exists,?_⟩
  rintro ⟨M,h⟩
  by_contra hd
  exact h.ne' (hi.closed_level hd ((data _ _).truncate M))

theorem Decides.hierarchy (hi : Decides i A) (s : Bool) :
    (Easy s A ↔ ∃ d, minor s i d mass = 0) ∧
    (¬Easy s A ↔ ∀ d, 0 < minor s i d mass) ∧
    (¬Easy s A ↔ ∀ d, ∃ M, 0 < minor s i d (cut M)) := by
  refine ⟨⟨fun he => ?_,?_⟩,hi.unbounded_iff.trans (forall_congr' (hi.test s)),
    hi.unbounded_iff.trans (forall_congr' (hi.finite_test s))⟩
  · obtain ⟨k,hk⟩ := hi.bound he
    refine ⟨k+1,hi.closed_level ?_ (data _ _)⟩
    rintro ⟨w,hw⟩
    exact Nat.not_succ_le_self k (hw.ge.trans (hk w))
  rintro ⟨d,hd⟩
  by_contra h
  exact ((hi.test s d).mp (hi.full h d)).ne' hd

end QGCT.Comparison
