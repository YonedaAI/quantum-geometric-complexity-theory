module

public import QGCT.Consistency.Fixed

/-!
# The ordered ternary-to-binary transition

A binary prefix is followed by a ternary suffix. All variable names
have one encoded length. The only permitted transition chooses the
first ternary clause and deletes one of its two leading literals.
In the original word these are adjacent equal-length intervals.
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

open UniformDiagonalization

namespace Width

variable {f : Word → Bool} {u v w : Term} {s t : Formula}

def unitWord (a : Term) : Word := First.tag (token a)

theorem cons_delimit (a : Term) (C : Clause ℕ) :
    delimit (code (a::C)) = unitWord a ++ delimit (code C) := by
  rw [code_cons]
  change First.tag _ ++ [false] = First.tag (token a) ++ (First.tag (code C) ++ [false])
  rw [tag_app,List.append_assoc]

theorem unitWord_length (a : Term) : (unitWord a).length = delta (encNat a.1).length := by
  have h := length_delimit (token a)
  change (unitWord a ++ [false]).length = _ at h
  rw [List.length_append,List.length_singleton,token_length] at h
  unfold delta
  omega

def Pair (n : ℕ) (x : Word) := ∃ s t, Regular n 2 s ∧ Regular n 3 t ∧ x = encCNF (s ++ t)

def Step (n : ℕ) (x y z : Word) :=
  ∃ (s t : Formula) (u v w : Term), Regular n 2 s ∧ Regular n 3 ([u,v,w]::t) ∧
    x = encCNF (s ++ [u,v,w]::t) ∧
    y = encCNF (s ++ [v,w]::t) ∧ z = encCNF (s ++ [u,w]::t)

def Adjacent (r : ℕ) (x y z : Word) :=
  ∃ a b c t : Word, b.length = r ∧ c.length = r ∧ b ≠ c ∧
    x = a ++ b ++ c ++ t ∧ y = a ++ c ++ t ∧ z = a ++ b ++ t

theorem Step.genuine (hs : Step n x y z) : Deletion.Split x y z ∧ y ≠ z := by
  obtain ⟨s,t,u,v,w,_,ht,rfl,rfl,rfl⟩ := hs
  have hn := (ht _ List.mem_cons_self).2.1
  have hd : u ≠ v := by intro he; simp [he] at hn
  exact ⟨canonical s t u v [w],distinct s t [w] hd⟩

theorem Step.adjacent (hs : Step n x y z) : Adjacent (delta n) x y z := by
  have hn := hs.genuine.2
  obtain ⟨s,t,u,v,w,_,ht,rfl,rfl,rfl⟩ := hs
  have ha := (ht _ List.mem_cons_self).2.2
  have hu := ha u List.mem_cons_self
  have hv := ha v (by simp)
  refine ⟨encCNF s,unitWord u,unitWord v,delimit (code [w]) ++ encCNF t,
    by rw [unitWord_length,hu],by rw [unitWord_length,hv],?_,?_,?_,?_⟩
  · intro he
    exact hn (by simp only [Catalog.Split.concat,clause_cons,cons_delimit,he])
  all_goals simp only [Catalog.Split.concat,clause_cons,cons_delimit,List.append_assoc]

theorem Adjacent.lengths {r : ℕ} (h : Adjacent r x y z) :
    y.length = z.length ∧ y.length + r = x.length ∧ 2*r ≤ x.length := by
  obtain ⟨a,b,c,t,hb,hc,_,rfl,rfl,rfl⟩ := h
  simp only [List.length_append]
  omega

theorem Step.nonbinary (hs : Step n x y z) : ¬ Binary x := by
  obtain ⟨s,t,u,v,w,_,_,rfl,_⟩ := hs
  intro h
  have := h [u,v,w] (by rw [decode]; simp)
  simp at this

theorem Regular.snoc (hs : Regular n 2 s) (ht : Regular n 3 ([u,v,w]::t)) :
    Regular n 2 (s ++ [[v,w]]) ∧ Regular n 2 (s ++ [[u,w]]) := by
  obtain ⟨_,hd,ha⟩ := ht _ List.mem_cons_self
  simp only [List.map_cons,List.map_nil,List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,
    List.nodup_nil,and_true,not_or] at hd
  constructor <;> intro C hc <;> rw [List.mem_append,List.mem_singleton] at hc
  · rcases hc with h|rfl
    · exact hs C h
    exact ⟨rfl,by simp [hd.2],fun a h => ha a (List.mem_cons_of_mem _ h)⟩
  rcases hc with h|rfl
  · exact hs C h
  exact ⟨rfl,by simp [hd.1.2],fun a h => ha a (by simp at h ⊢; tauto)⟩

theorem Step.stages (hs : Step n x y z) : Pair n x ∧ Pair n y ∧ Pair n z := by
  obtain ⟨s,t,u,v,w,h₁,h₂,rfl,rfl,rfl⟩ := hs
  obtain ⟨hy,hz⟩ := h₁.snoc h₂
  have ht : Regular n 3 t := fun C hc => h₂ C (List.mem_cons_of_mem _ hc)
  exact ⟨⟨_,_,h₁,h₂,rfl⟩,⟨_,_,hy,ht,by simp⟩,⟨_,_,hz,ht,by simp⟩⟩


end Width

end QGCT.Consistency
