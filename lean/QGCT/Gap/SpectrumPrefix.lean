module

public import QGCT.Gap.SpectrumSystem

/-!
# Reading a sum as an addition system

Every summand has a label. Repeating a label forces
the assigned quantity to be counted repeatedly.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V E I : Type} {n m k b N M : ℕ}

def partialSum (w : Fin m → ℕ) (r : Fin (m+1)) :=
  ∑ i : Fin m, if i.val < r.val then w i else 0

@[simp] theorem partial_zero (w : Fin m → ℕ) : partialSum w 0 = 0 := by simp [partialSum]

@[simp] theorem partial_last (w : Fin m → ℕ) : partialSum w (Fin.last m) = ∑ i, w i := by
  simp [partialSum]

theorem partial_succ (w : Fin m → ℕ) (i : Fin m) :
    partialSum w i.succ = partialSum w i.castSucc + w i := by
  have h (j : Fin m) : (if j.val < i.succ.val then w j else 0) =
      (if j.val < i.castSucc.val then w j else 0) + (if j = i then w j else 0) := by
    simp only [Fin.val_succ,Fin.val_castSucc]
    split_ifs <;> omega
  simp only [partialSum,h,sum_add_distrib,Finset.sum_ite_eq',mem_univ,↓reduceIte]

theorem partial_bound (w : Fin m → ℕ) (i : Fin (m+1)) : partialSum w i ≤ ∑ j, w j :=
  sum_le_sum fun j _ => by split <;> omega

def chain (φ : Fin m → I) : System (Fin (m+1) ⊕ I) (Option (Fin m)) where
  unit := .inl (Fin.last m)
  x i := .inl (i.elim 0 Fin.castSucc)
  y i := i.elim (.inl 0) (fun j => .inr (φ j))
  z i := .inl (i.elim 0 Fin.succ)

theorem chain_only {φ : Fin m → I} (h : (chain φ).Accepts N) :
    ∃ q : I → ℕ, (∑ i, q (φ i)) = N := by
  obtain ⟨t,ht⟩ := h
  let q (i : I) := t (.inr i)
  have he (r : Fin (m+1)) : partialSum (q ∘ φ) r = t (.inl r) := by
    induction r using Fin.induction with
    | zero =>
      have h₀ : t (.inl 0) + t (.inl 0) = t (.inl 0) := ht.add none
      rw [partial_zero]
      omega
    | succ i ih =>
      rw [partial_succ,ih]
      exact ht.add (some i)
  exact ⟨q,by simpa using (he (Fin.last m)).trans ht.start⟩

theorem chain_of {φ : Fin m → I} (q : I → ℕ) (hq : (∑ i, q (φ i)) = N) :
    (chain φ).Accepts N := by
  let t : Fin (m+1) ⊕ I → ℕ := Sum.elim (partialSum (q ∘ φ)) (fun i => min (q i) N)
  refine ⟨t,?_,?_,?_⟩
  · rintro (r|i)
    · exact (partial_bound _ r).trans_eq hq
    exact min_le_right _ _
  · exact (partial_last _).trans hq
  rintro (_|i)
  · change partialSum (q ∘ φ) 0 + partialSum (q ∘ φ) 0 = partialSum (q ∘ φ) 0
    simp
  have hle : q (φ i) ≤ N := (single_le_sum (f:=q ∘ φ)
    (fun j _ => Nat.zero_le _) (mem_univ i)).trans_eq hq
  change partialSum (q ∘ φ) i.castSucc + min (q (φ i)) N = partialSum (q ∘ φ) i.succ
  rw [partial_succ,min_eq_left hle]
  rfl

theorem chain_iff (φ : Fin m → I) :
    (chain φ).Accepts N ↔ ∃ q : I → ℕ, (∑ i, q (φ i)) = N :=
  ⟨chain_only,fun ⟨q,hq⟩ => chain_of q hq⟩

variable [Fintype I]

abbrev Copies (a : I → ℕ) := Σ i, Fin (a i)

def owner (a : I → ℕ) (r : Fin (Fintype.card (Copies a))) :=
  ((Fintype.equivFin (Copies a)).symm r).1

theorem owner_sum (a q : I → ℕ) :
    ∑ j, q (owner a j) = ∑ i, a i * q i := by
  rw [show (∑ j, q (owner a j)) = ∑ p : Copies a, q p.1 from
    (Fintype.equivFin (Copies a)).symm.sum_comp (fun p => q p.1),Fintype.sum_sigma]
  simp

theorem representation (a : I → ℕ) (N : ℕ) :
    (chain (owner a)).Accepts N ↔ ∃ q : I → ℕ, (∑ i, a i * q i) = N := by
  simp only [chain_iff,owner_sum]

end QGCT.Gap.Cover.Spectrum
