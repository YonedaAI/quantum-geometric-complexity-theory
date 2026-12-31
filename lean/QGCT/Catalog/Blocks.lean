module

public import QGCT.Catalog.Singletons

/-!
# A fixed base of two-row indicators and their complements

Partition the rows into blocks of 1024 rows. Select the empty mask and
all one- and two-row masks within each block. Starting with singleton
indicators, every positive mask costs one OR at most. Its opposite
polarity costs one NOT.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Moves

variable {Q : Family m} {B A S : Pool m} {D E : Set (BitString m)}
  {f g u v : BooleanFunction m}

abbrev Rows (m l : ℕ) := (Fin l × Fin 1024) ≃ BitString m
abbrev Code (l : ℕ) := Option (Fin l × Fin 1024 × Fin 1024)

variable {l : ℕ}

def marker (e : Rows m l) : Code l → Set (BitString m)
  | none => ∅
  | some (t,i,j) => {e (t,i),e (t,j)}

def masks (e : Rows m l) : Family m := Set.range (marker e)

theorem empty_mem (e : Rows m l) : ∅ ∈ masks e := ⟨none,rfl⟩

theorem singleton_mem (e : Rows m l) (x : BitString m) : {x} ∈ masks e := by
  obtain ⟨⟨t,i⟩,rfl⟩ := e.surjective x
  exact ⟨some (t,i,i),by simp [marker]⟩

theorem row_count (e : Rows m l) : l * 1024 = 2^m := by
  simpa [BitString,Fintype.card_fun] using Fintype.card_congr e

theorem code_count (e : Rows m l) : Fintype.card (Code l) = 1024 * 2^m + 1 := by
  rw [← row_count e]
  simp only [Code,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
  rw [← Nat.mul_assoc,Nat.mul_comm 1024]

theorem sources (e : Rows m l) :
    ∃ B : Pool m, Internal B ∧ Ready (masks e) B ∧ B.ncard ≤ m + 2052 * 2^m + 2 := by
  let F (i : Code l) := bit (marker e i)
  let G (i : Code l) := fun x => !F i x
  let U := inputs (U := Bool) m ∪ Set.range fun x : BitString m => bit ({x} : Set (BitString m))
  have hs (i : Code l) : Synthesis interpretation U {F i} 1 := by
    rcases i with _|⟨t,i,j⟩
    · have he : F none = fun _ => false := by funext x; simp [F,bit,marker]
      rw [he]
      exact Synthesis.const _
    have hu (y : BitString m) : Synthesis interpretation U {bit {y}} 0 :=
      Synthesis.of_mem (Or.inr ⟨y,rfl⟩)
    have he : F (some (t,i,j)) = fun x => bit {e (t,i)} x || bit {e (t,j)} x := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [F,bit,marker]
    rw [he]
    exact (hu _).or (hu _)
  have hf := (singletons m).trans (Synthesis.family F (fun _ => 1) hs)
  have hg (i : Code l) :
      Synthesis interpretation (inputs m ∪ Set.range F) {G i} 1 :=
    (Synthesis.of_mem (f := F i) (Or.inr ⟨i,rfl⟩)).not
  have ht := hf.comp (Synthesis.family G (fun _ => 1) hg)
  obtain ⟨k,p,hp,_,hu⟩ := ht 0 .empty (inputs_subset_available _)
  refine ⟨available interpretation p, Internal.available p, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨hu (.inl ⟨i,rfl⟩),hu (.inr ⟨i,rfl⟩)⟩
  refine (available_card_le p).trans ?_
  have hc := code_count e
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one] at hp
  omega

end Moves

end QGCT.Catalog
