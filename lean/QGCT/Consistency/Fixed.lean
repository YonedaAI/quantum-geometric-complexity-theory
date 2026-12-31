module

public import QGCT.Consistency.Boundary
public import CslibFrontier.Logics.Propositional.CNF.PolyTimeWithInput

/-!
# Uniformly padded variable names

Raise every variable name by a common power of two. Each literal
then has the same encoded length, with an arbitrarily prescribed
lower bound. The relabeling is polynomial for a fixed padding
parameter and preserves exact-three distinctness and satisfiability.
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

def Aligned (n : ℕ) (C : Clause ℕ) := ∀ a ∈ C, (encNat a.1).length = n

def Regular (n r : ℕ) (φ : Formula) :=
  ∀ C ∈ φ, C.length = r ∧ (C.map Prod.fst).Nodup ∧ Aligned n C

def magnify (k : ℕ) (φ : Formula) := (encCNF φ).length + k

def rename (k : ℕ) (φ : Formula) (v : ℕ) := 2^magnify k φ + v

def raised (k : ℕ) (φ : Formula) := φ.relabel (rename k φ)

theorem injective (k : ℕ) (φ : Formula) : Function.Injective (rename k φ) :=
  fun _ _ he => Nat.add_left_cancel he

theorem raised_sat (k : ℕ) (φ : Formula) : (raised k φ).Satisfiable ↔ φ.Satisfiable :=
  CNF.satisfiable_relabel (injective k φ) φ

open ComputableInPolyTime in
theorem raised_poly (k : ℕ) : ComputableInPolyTime (raised k) encCNF encCNF := by
  have hn : ComputableInPolyTime (fun z : Formula × ℕ => rename k z.1 z.2)
      (encProd encCNF encNat) encNat :=
    binary_add' (binary_two_pow.comp (unary_add'
      (length_bits_comp (encoding_comp (fst encCNF encNat))) (const k))) (snd _ _)
  exact CNF.computableInPolyTime_relabelWithInput
    (f := rename k) (φ := fun a : Formula => a) (encV := encNat) (encW := encNat) id' hn

theorem name_bound (hc : C ∈ φ) (ha : a ∈ C) : (encNat a.1).length ≤ (encCNF φ).length := by
  obtain ⟨s,t,he⟩ := List.mem_iff_append.mp hc
  obtain ⟨u,v,hv⟩ := List.mem_iff_append.mp ha
  have hh (A B : Clause ℕ) : code (A ++ B) = code A ++ code B := by simp [code]
  rw [he,Catalog.Split.concat,List.length_append,clause_cons,List.length_append,
    length_delimit,hv,hh,code_cons,List.length_append,List.length_append,token_length]
  omega

theorem raised_size (k : ℕ) (hc : C ∈ φ) (ha : a ∈ C) :
    (encNat (rename k φ a.1)).length = magnify k φ + 1 := by
  have hx : Nat.size a.1 ≤ magnify k φ := by
    rw [← Nat.size_eq_bits_len]
    exact (name_bound hc ha).trans (Nat.le_add_right _ k)
  have hn := Nat.size_le.mp hx
  exact Catalog.Split.number_length (d := magnify k φ) ⟨_,hn⟩

theorem raised_regular (k : ℕ) (h : φ.IsExactThreeDistinct) :
    Regular (magnify k φ+1) 3 (raised k φ) := by
  intro C hc
  obtain ⟨D,hD,rfl⟩ := List.mem_map.mp hc
  obtain ⟨hl,hn⟩ := h _ hD
  refine ⟨by simpa [Clause.relabel] using hl,?_,?_⟩
  · simpa only [Clause.relabel,List.map_map,Function.comp_def,Prod.map_fst] using
      hn.map (injective k φ)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact raised_size _ hD hb


end Width

end QGCT.Consistency
