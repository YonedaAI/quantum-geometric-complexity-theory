module

public import QGCT.Catalog.Layers

/-!
# A recursive family of palettes from disjoint indicator functions

Each leaf starts with eight indicators. Two children with equally many
indicators have disjoint regions. At every internal node the number of
menu entries quadruples while the number of original indicators doubles.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Palette

variable {S : Pool m}

def seeds : ℕ → ℕ
  | 0 => 8
  | t + 1 => seeds t + seeds t

def level : ℕ → ℕ
  | 0 => 8
  | t + 1 => 4 * level t

theorem seeds_eq (t : ℕ) : seeds t = 8 * 2^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [seeds,ih,Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]

theorem level_eq (t : ℕ) : level t = 8 * 4^t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [level,ih,Nat.pow_succ,Nat.mul_comm 4 (8 * 4^t),Nat.mul_assoc]

theorem level_min (t : ℕ) : 8 ≤ level t := by
  rw [level_eq]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

/-- A set of distinguishable, mutually exclusive starting functions. -/
structure Basis (S : Pool m) (l : ℕ) where
  test : Fin l → BooleanFunction m
  free : ∀ i, test i ∈ S
  unique : Function.Injective test
  apart : ∀ i j x, test i x = true → test j x = true → i = j

def Basis.region (A : Basis S k) : Set (BitString m) := {x | ∃ i, A.test i x = true}

def Basis.restrict {l : ℕ} (A : Basis S k) (f : Fin l → Fin k)
    (hf : Function.Injective f) : Basis S l where
  test := A.test ∘ f
  free := fun _ => A.free _
  unique := A.unique.comp hf
  apart := fun _ _ x hu hv => hf (A.apart _ _ x hu hv)

def Grows (S : Pool m) (l k : ℕ) := ∀ A : Basis S l,
  ∃ P : Palette S k, P.Rich ∧ P.region ⊆ A.region

theorem halves {l : ℕ} (hg : Grows S l k) (A : Basis S (l+l)) :
    ∃ P Q : Palette S k, P.Rich ∧ Q.Rich ∧ Disjoint P.region Q.region ∧
      P.region ∪ Q.region ⊆ A.region := by
  obtain ⟨P,hp,hr⟩ := hg (A.restrict (Fin.castAdd l) (Fin.castAdd_injective _ _))
  obtain ⟨Q,hq,hs⟩ := hg (A.restrict (Fin.natAdd l) (Fin.natAdd_injective _ _))
  refine ⟨P,Q,hp,hq,Set.disjoint_left.mpr ?_,?_⟩
  · intro x u v
    obtain ⟨i,hi⟩ := hr u
    obtain ⟨j,hj⟩ := hs v
    have he := A.apart (Fin.castAdd l i) (Fin.natAdd l j) x hi hj
    have he' : i.val = l + j.val := congrArg Fin.val he
    omega
  rintro x (u|v)
  · obtain ⟨i,hi⟩ := hr u
    exact ⟨Fin.castAdd l i, hi⟩
  obtain ⟨j,hj⟩ := hs v
  exact ⟨Fin.natAdd l j, hj⟩

theorem tree (S : Pool m) (t : ℕ) : Grows S (seeds t) (level t) := by
  induction t with
  | zero =>
    intro A
    exact ⟨initial A.test A.free A.unique,initial_rich _ _ _,Set.Subset.rfl⟩
  | succ t ih =>
    intro A
    obtain ⟨P,Q,hp,hq,hd,hs⟩ := halves ih A
    exact ⟨P.merge Q _ hd,expand hp hq hd (level_min t),hs⟩

end Palette

end QGCT.Catalog
