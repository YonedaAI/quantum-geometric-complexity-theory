module

public import QGCT.Consistency.Syntax

/-!
# A deletion-closed family with an untouched suffix

The formula has a mutable prefix of bounded-width, nonempty clauses.
All names in that prefix have the same encoded length. The immutable
suffix consists of unit clauses. All descendants preserve the number
of clauses and stay on one arithmetic progression of word lengths.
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

def Clean (k n : ℕ) (C : Clause ℕ) :=
  C ≠ [] ∧ C.length ≤ k ∧ C.Nodup ∧ ∀ a ∈ C, (encNat a.1).length = n

def Units (ρ : Formula) := ∀ C ∈ ρ, C.length = 1

def Band (k n j m : ℕ) (ρ : Formula) (x : Word) :=
  ∃ φ : Formula, x = encCNF (φ ++ ρ) ∧ φ.length = j ∧
    (∀ C ∈ φ, Clean k n C) ∧ ∃ h : ℕ, x.length + h*delta n = m

theorem Clean.keep (h : Clean k n A) (hb : B.Sublist A) (hne : B ≠ []) : Clean k n B :=
  ⟨hne,hb.length_le.trans h.2.1,h.2.2.1.sublist hb,fun a ha => h.2.2.2 a (hb.subset ha)⟩

theorem Clean.skip (h : Clean k n (a::b'::C)) :
    Clean k n (b'::C) ∧ Clean k n (a::C) ∧ a ≠ b' ∧
    (encNat a.1).length = n ∧ (encNat b'.1).length = n := by
  have hh := h.2.2.1
  rw [List.nodup_cons] at hh
  exact ⟨h.keep ((List.Sublist.refl _).cons _) (by simp),
    h.keep (((List.Sublist.refl C).cons b').cons_cons a) (by simp),
    fun ha => hh.1 (by simp [ha]),h.2.2.2 _ (by simp),h.2.2.2 _ (by simp)⟩

theorem Band.length (h : Band k n j m ρ x) : x.length ≤ m := by
  obtain ⟨_,_,_,_,_,he⟩ := h
  omega

theorem Band.suffix (h : Band k n j m ρ x) : ∃ s, x = s ++ encCNF ρ := by
  obtain ⟨φ,rfl,_⟩ := h
  exact ⟨_,Catalog.Split.concat _ _⟩

theorem Band.large (h : Band k n j m ρ x) : (encCNF ρ).length ≤ x.length := by
  obtain ⟨s,rfl⟩ := h.suffix
  rw [List.length_append]
  exact Nat.le_add_left _ _

theorem Band.canonical (h : Band k n j m ρ x) : encCNF (formula x) = x := by
  obtain ⟨_,rfl,_⟩ := h
  rw [decode]

theorem Band.width (h : Band k n j m ρ x) (hu : Units ρ) (hk : 0 < k) :
    ∀ C ∈ formula x, C ≠ [] ∧ C.length ≤ k := by
  obtain ⟨φ,rfl,_,hc,_⟩ := h
  rw [decode]
  intro C hC
  rcases List.mem_append.mp hC with hC|hC
  · exact ⟨(hc C hC).1,(hc C hC).2.1⟩
  have h₁ := hu C hC
  exact ⟨fun he => by simp [he] at h₁,by omega⟩

theorem Band.split (h : Band k n j m ρ x) (hu : Units ρ) (ht : ¬ Thin x) :
    ∃ y z, Deletion.Split x y z ∧ Band k n j m ρ y ∧ Band k n j m ρ z ∧
      y ≠ z ∧ y.length + delta n = x.length ∧ z.length + delta n = x.length := by
  obtain ⟨φ,rfl,hj,hc,t,he⟩ := h
  unfold Thin at ht
  rw [decode] at ht
  push Not at ht
  obtain ⟨C,hC,hl⟩ := ht
  have hh := (List.mem_append.mp hC).resolve_right (fun h => by have := hu _ h; omega)
  obtain ⟨a,b,C,rfl⟩ : ∃ a b C', C = a::b::C' := by
    match C with
    | [] | [_] => simp at hl
    | a::b::C => exact ⟨a,b,C,rfl⟩
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp hh
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := (hc _ (by simp : a::b::C ∈ p ++ (a::b::C)::q)).skip
  rw [List.append_assoc,List.cons_append] at he ⊢
  have hb (D : Clause ℕ) (hd : Clean k n D)
      (hx : (encCNF (p ++ D::(q ++ ρ))).length + delta n =
        (encCNF (p ++ (a::b::C)::(q ++ ρ))).length) :
      Band k n j m ρ (encCNF (p ++ D::(q ++ ρ))) := by
    refine ⟨p ++ D::q,by simp,by simpa using hj,?_,t+1,?_⟩
    · intro E hE
      simp only [List.mem_append,List.mem_cons] at hE
      rcases hE with h|rfl|h
      · exact hc _ (by simp [h])
      · exact hd
      exact hc _ (by simp [h])
    rw [Nat.succ_mul]
    omega
  have hy := decrease p (q ++ ρ) a [] (b::C) h₄
  have hz := decrease p (q ++ ρ) b [a] C h₅
  exact ⟨_,_,Consistency.canonical p (q ++ ρ) a b C,hb _ h₁ hy,hb _ h₂ hz,
    distinct _ _ _ h₃,hy,hz⟩


end QGCT.Consistency
