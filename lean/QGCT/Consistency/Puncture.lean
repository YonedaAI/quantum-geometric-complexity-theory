module

public import QGCT.Consistency.DisjointAnchors

/-!
# A decoder-invariant obstruction to canonical disjointness

A single mistake can produce many distinct raw failures while every
conflict uses the same decoded child. On the one-clause sector a fixed
polynomial language realizes this behavior. Removing that same decoded
unit from the SAT language gives the obstruction on all inputs, with
no assumption on the complexity of the latter language.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Puncture

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix QGCT.Deletion

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

open Cslib.Complexity.UniformDiagonalization

variable {r s t u v w : Word} {a : Term} {i c N : ℕ}

open Duplicate


def point : Formula := [[(0,true)]]
def double : Formula := [[(0,true),(0,true)]]

def OneHole (F : Set Word) := ∀ x, Active 1 x → (x ∈ F ↔ formula x ≠ point)

def easy : Set Word := {x | formula x ≠ point}

def punctured : Set Word := {x | x ∈ Prefix.sat.language ∧ formula x ≠ point}

theorem active_sat (ha : Active 1 x) : x ∈ Prefix.sat.language := by
  obtain ⟨C,hC⟩ := List.length_eq_one_iff.mp ha.1
  have hv := ha.2
  rw [slots,hC,CNF.length_vars,List.map_singleton,List.sum_singleton] at hv
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil C (List.length_pos_iff.mp hv)
  rw [semantics,hC]
  refine ⟨fun _ => a.2,?_⟩
  rw [CNF.eval_eq_true_iff]
  intro D hd
  rw [List.mem_singleton.mp hd,Clause.eval_eq_true_iff]
  exact ⟨a,ha,rfl⟩

theorem easy_poly : easy ∈ P encBits := by
  have hp : ComputableInPolyTime (fun x => decide (formula x ≠ point)) encBits encBool := by
    fun_prop [formula]
  exact ⟨_,hp,fun _ => by simp [easy]⟩

theorem easy_hole : OneHole easy := fun _ _ => Iff.rfl

theorem punctured_hole : OneHole punctured := by
  intro x hx
  exact ⟨fun h => h.2,fun h => ⟨active_sat hx,h⟩⟩

theorem easy_decoded : Anchor.Decoded easy := fun _ _ he => by simp [easy,he]

theorem punctured_decoded : Anchor.Decoded punctured := by
  intro x y he
  exact and_congr (Anchor.sat_decoded _ _ he) (by rw [he])

theorem OneHole.not_fresh (H : OneHole F) : ¬Anchor.Fresh F := by
  intro hf
  have hu := hf [] 0 1 (by simp [CNF.vars]) (by simp [CNF.vars])
  have h (a : ℕ) : Active 1 (encCNF [[(a,true)]]) := by
    rw [Active,clauses,slots,decode]; exact ⟨rfl,by simp [CNF.length_vars]⟩
  rw [H _ (h 0),H _ (h 1),decode,decode] at hu
  exact hu.mpr (by simp [point]) rfl

theorem forced (hs : Deletion.Split x y z) :
    (formula y = point ∧ formula z = point) ↔ formula x = double := by
  obtain ⟨_,_,p,q,a,b,s,hx,hy,hz⟩ := hs
  rw [hx,hy,hz,point,double]
  cases p with
  | cons c p => simp
  | nil =>
    simp only [List.nil_append,List.cons.injEq]
    tauto

theorem OneHole.children (H : OneHole F) (ha : Active 1 x) (hf : Fails F x y z) :
    (formula x = point ∨ formula x = double) ∧ formula y = point ∧ formula z = point := by
  obtain ⟨hy,hz⟩ := ha.children hf
  rcases hf with ⟨h₁,h₂,ht,he⟩|⟨hs,he⟩
  · subst y z
    have hh := ht.correct.mp (active_sat ha)
    have hp : formula x = point := by
      by_contra hn
      exact he (iff_of_true ((H _ ha).mpr hn) hh)
    exact ⟨Or.inl hp,hp,hp⟩
  have h₁ : formula x ≠ point := by
    intro hn
    obtain ⟨_,_,hh,_,h,_⟩ := split_count hs
    have hx : slots x = 1 := by rw [slots,hn]; rfl
    omega
  have hl : ¬(y ∈ F ∨ z ∈ F) := fun h => he (iff_of_true ((H _ ha).mpr h₁) h)
  have h₂ : formula y = point := of_not_not fun h => hl (Or.inl ((H _ hy).mpr h))
  have h₃ : formula z = point := of_not_not fun h => hl (Or.inr ((H _ hz).mpr h))
  exact ⟨Or.inr ((forced hs).mp ⟨h₂,h₃⟩),h₂,h₃⟩

theorem OneHole.exact (H : OneHole F) (ha : Active 1 x) :
    Detects F x ↔ formula x = point ∨ formula x = double := by
  constructor
  · intro hd
    obtain ⟨y,z,hh⟩ := detected.mp hd
    exact (H.children ha hh).1
  rintro (hh|hh)
  · have ht : Thin x := by
      intro C hc
      rw [hh,point,List.mem_singleton] at hc
      rw [hc]; rfl
    exact Or.inl ⟨ht,fun he => (H _ ha).mp (he.mpr (ht.correct.mp (active_sat ha))) hh⟩
  obtain ⟨y,z,hs⟩ := split_at (p := []) (q := []) (a := (0,true)) (b := (0,true)) (s := []) hh
  obtain ⟨hy,hz⟩ := (forced hs).mpr hh
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := split_count hs
  refine Or.inr ⟨y,z,hs,fun he => ?_⟩
  have hp := he.mp ((H _ ha).mpr (by rw [hh]; simp [double,point]))
  exact hp.elim (fun h => (H y ⟨h₁.trans ha.1,h₃⟩).mp h hy)
    (fun h => (H z ⟨h₂.trans ha.1,h₄⟩).mp h hz)

theorem active_of_type (h : formula x = point ∨ formula x = double) : Active 1 x := by
  unfold Active slots clauses
  rcases h with he|he <;> rw [he] <;> decide

theorem except_point (h : formula x ≠ point) : Right punctured x :=
  ⟨fun hh => hh.1,fun hh => ⟨hh,h⟩⟩

theorem active_failure (h : Fails punctured x y z) : Active 1 x := by
  have hh : formula x = point ∨ formula y = point ∨ formula z = point := by
    by_contra! hn
    exact detects.mp (h.congr (except_point hn.1) (except_point hn.2.1)
      (except_point hn.2.2)).detect (correct _)
  rcases h with ⟨hy,hz,_⟩|⟨hs,_⟩
  · subst y z
    exact active_of_type (.inl (by simpa using hh))
  obtain ⟨h₁,h₂,_,_,h₃,_⟩ := split_count hs
  rcases hh with hx|hy|hz
  · exact active_of_type (.inl hx)
  · exact ⟨h₁.symm.trans (active_of_type (.inl hy)).1,by omega⟩
  exact ⟨h₂.symm.trans (active_of_type (.inl hz)).1,by omega⟩

theorem exact_raw (x : Word) :
    Detects punctured x ↔ formula x = point ∨ formula x = double := by
  constructor
  · intro hd
    obtain ⟨y,z,hf⟩ := detected.mp hd
    exact (punctured_hole.children (active_failure hf) hf).1
  exact fun he => (punctured_hole.exact (active_of_type he)).mpr he

theorem exact_canonical {φ ψ ρ : Formula} (h : Fails punctured (encCNF φ) (encCNF ψ) (encCNF ρ)) :
    (φ = point ∨ φ = double) ∧ ψ = point ∧ ρ = point := by
  simpa only [decode] using punctured_hole.children (active_failure h) h

theorem one_shared (H : OneHole F) (ha : Active 1 x) (hf : Fails F x y z)
    (hcan : encCNF (formula y) = y) :
    y = encCNF point := by
  rw [← hcan,(H.children ha hf).2.1]

theorem actual (j : ℕ) :
    ∃ i ≥ j, Anchor.Decoded (Uniform.Search.base i) ∧
      ¬Anchor.Fresh (Uniform.Search.base i) ∧ OneHole (Uniform.Search.base i) ∧
      Burst (Uniform.Search.base i) 1 := by
  obtain ⟨i,hi,he⟩ := exists_setOf_pIndexed_eq easy_poly j
  have he : Uniform.Search.base i = easy := he
  refine ⟨i,hi,?_⟩
  rw [he]
  have h := active_of_type (x := encCNF point) (.inl (decode _))
  exact ⟨easy_decoded,easy_hole.not_fresh,easy_hole,burst h (fun hh =>
    (easy_hole _ h).mp (hh.mpr (active_sat h)) (decode _))⟩

end QGCT.Consistency.Puncture
