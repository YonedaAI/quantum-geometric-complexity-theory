module

public import QGCT.Consistency.Joint

/-!
# Erasing any number of literals while retaining binary clauses

Every clause has two or three distinct names, all of one fixed
binary width. An erasure can shorten any subset of ternary clauses
to binary subclauses. A strict erasure decreases the number of
ternary clauses. No renaming or change of clause order is used.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Faces

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization QGCT.Consistency.Benchmark

variable {A B C : Clause ℕ} {φ ψ ρ s t : Formula} {u v w : Term} {τ : ℕ → Bool}


def Block (n : ℕ) (C : Clause ℕ) :=
  2 ≤ C.length ∧ C.length ≤ 3 ∧ (C.map Prod.fst).Nodup ∧ Width.Aligned n C

def Mixed (n : ℕ) (φ : Formula) := ∀ C ∈ φ, Block n C

def degree : Formula → ℕ
  | [] => 0
  | C::s => (C.length-2) + degree s

def Trim (ψ φ : Formula) :=
  List.Forall₂ (fun B C => B.Sublist C ∧ 2 ≤ B.length) ψ φ

theorem Mixed.head (h : Mixed n (C::s)) : Block n C := h _ List.mem_cons_self

theorem Mixed.tail (h : Mixed n (C::s)) : Mixed n s :=
  fun _ hc => h _ (List.mem_cons_of_mem _ hc)

theorem Mixed.of_three (h : Width.Regular n 3 φ) : Mixed n φ := by
  intro C hc
  obtain ⟨he,hd,ha⟩ := h _ hc
  exact ⟨by omega,he.le,hd,ha⟩

theorem Mixed.self (h : Mixed n φ) : Trim φ φ := by
  induction φ with
  | nil => exact .nil
  | cons C s ih => exact .cons ⟨List.Sublist.refl _,h.head.1⟩ (ih h.tail)

theorem Mixed.erase (h : Mixed n (s ++ C::t)) (he : B.Sublist C) (hb : 2 ≤ B.length) :
    Trim (s ++ B::t) (s ++ C::t) := by
  induction s with
  | nil => exact .cons ⟨he,hb⟩ (Mixed.self (h := h.tail))
  | cons A s ih => exact .cons ⟨List.Sublist.refl _,h.head.1⟩ (ih h.tail)

theorem Trim.properties (h : Trim ψ φ) (hp : Mixed n φ) :
    Mixed n ψ ∧ degree ψ ≤ degree φ ∧ (degree ψ = degree φ → ψ = φ) := by
  unfold Trim at h
  induction h with
  | nil => exact ⟨hp,le_rfl,fun _ => rfl⟩
  | @cons B C ψ φ h ht ih =>
    obtain ⟨hb,hc⟩ := h
    obtain ⟨hψ,hd,he⟩ := ih hp.tail
    obtain ⟨hl,hu,hn,ha⟩ := hp.head
    have hm := hb.length_le
    simp only [degree]
    refine ⟨?_,by omega,fun heq => ?_⟩
    · intro A hA
      rcases List.mem_cons.mp hA with rfl|hA
      · exact ⟨hc,hm.trans hu,(hb.map _).nodup hn,fun _ hv => ha _ (hb.subset hv)⟩
      exact hψ _ hA
    rw [hb.eq_of_length (by omega),he (by omega)]

theorem Trim.shorter (h : Trim ψ φ) (hp : Mixed n φ) (hn : ψ ≠ φ) :
    degree ψ < degree φ :=
  lt_of_le_of_ne (h.properties hp).2.1 (fun he => hn ((h.properties hp).2.2 he))

theorem degree_append (s t : Formula) : degree (s ++ t) = degree s + degree t := by
  induction s with
  | nil => simp [degree]
  | cons _ _ ih => simp [degree,ih,Nat.add_assoc]

theorem Mixed.binary (h : Mixed n φ) (hz : degree φ = 0) : Width.Binary (encCNF φ) := by
  unfold Width.Binary
  rw [decode]
  intro C hc
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hc
  rw [degree_append,degree] at hz
  omega

theorem Mixed.has_three (h : Mixed n φ) (hh : 0 < degree φ) :
    ∃ s t u v w, φ = s ++ ([u,v,w] : Clause ℕ)::t := by
  by_contra! hn
  induction φ with
  | nil => simp [degree] at hh
  | cons C φ ih =>
    have ht : C.length ≤ 2 := by
      by_contra! hu
      have := h.head.2.1
      obtain ⟨u,v,w,rfl⟩ := Width.three (show C.length = 3 by omega)
      exact hn [] φ u v w rfl
    rw [degree,Nat.sub_eq_zero_of_le ht,zero_add] at hh
    exact ih h.tail hh (fun s t u v w he => hn (C::s) t u v w (by simp [he]))

end QGCT.Consistency.Faces
