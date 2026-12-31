module

public import QGCT.Cycles.SatCloudCuts

/-!
# Certificates sharing the same short variable addresses

A fixed satisfying assignment uses only addresses in the common
short range and at most d further names, regardless of clause count.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

namespace Interpolate
variable {x y u v : Word} {a s j : ℕ} {g h : Word → Bool}

variable {τ : ℕ → Bool} {w : Word} {l : Literal ℕ}

def Permit (τ : ℕ → Bool) (a d : ℕ) (x : Word) :=
  ∃ S : Finset ℕ, S.card ≤ d ∧ ∀ C ∈ formula x, ∃ l ∈ C,
    Literal.eval τ l = true ∧ (l.1 < 2^a ∨ l.1 ∈ S)

theorem Permit.mono (h : Permit τ a d x) (he : d ≤ s) : Permit τ a s x := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS.trans he,hs⟩

theorem Permit.positive (h : Permit τ a d x) : x ∈ sat.language := by
  obtain ⟨S,hS,hs⟩ := h
  refine (semantics x).mpr ⟨τ,List.all_eq_true.mpr (fun C hC => ?_)⟩
  obtain ⟨l,hl,he,_⟩ := hs _ hC
  exact List.any_eq_true.mpr ⟨_,hl,he⟩

theorem Permit.density (h : Permit τ a d x) (hx : x.length = n) :
    2^n ≤ Fintype.card (Accepted x n) * 2^(2^a+d) := by
  obtain ⟨S,hS,hs⟩ := h
  let T := (range (2^a) ∪ S) ∩ (formula x).vars.toFinset
  have ht : T.card ≤ 2^a+d := by
    refine (card_le_card inter_subset_left).trans ((card_union_le ..).trans ?_)
    rw [card_range]
    omega
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  have hv (v : T) : v.val ∈ (formula x).vars := List.mem_toFinset.mp (mem_inter.mp v.property).2
  let idx : Fin T.card → Fin n := fun i => coord hx (hv (e i))
  refine le_trans (b := Fintype.card (Accepted x n) * 2^T.card)
    (Certificate.budget (w := assigned x n τ) ⟨idx,?_⟩)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ht))
  intro v hh
  let σ := SAT.assignment (formula x) (List.ofFn v)
  change CNF.eval σ (formula x) = true
  refine List.all_eq_true.mpr fun C hC => ?_
  obtain ⟨l,hl,he,hl'⟩ := hs C hC
  have hj : l.1 ∈ (formula x).vars :=
    List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨_,hC,hl⟩,rfl⟩
  let i : T := ⟨l.1,mem_inter.mpr ⟨mem_union.mpr (hl'.imp_left mem_range.mpr),
    List.mem_toFinset.mpr hj⟩⟩
  have hh' := hh (e.symm i)
  unfold idx at hh'
  rw [e.apply_symm_apply] at hh'
  have he' : σ l.1 = τ l.1 :=
    (assignment_coord hx hj v).trans (hh'.trans (assigned_coord hx hj τ))
  refine List.any_eq_true.mpr ⟨_,hl,?_⟩
  simpa only [Literal.eval,he'] using he

theorem parse_cons (w x : Word) :
    formula (delimit w ++ x) = clause w :: formula x := by
  rw [parse,frames_delimit_append,List.map_cons,parse]

theorem Permit.short (h : Permit τ a d x) (hl : l ∈ clause w) (he : Short τ a l) :
    Permit τ a d (delimit w ++ x) := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,?_⟩
  rw [parse_cons]
  exact fun C hC => (List.mem_cons.mp hC).elim
    (fun ht => ht.symm ▸ ⟨l,hl,he.2,Or.inl he.1⟩) (hs C)

theorem Permit.extra (h : Permit τ a d x) (hl : l ∈ clause w)
    (he : Literal.eval τ l = true) : Permit τ a (d+1) (delimit w ++ x) := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨Insert.insert l.1 S,(card_insert_le l.1 S).trans (by omega),?_⟩
  rw [parse_cons]
  intro C hC
  rcases List.mem_cons.mp hC with rfl|hh
  · exact ⟨l,hl,he,Or.inr (mem_insert_self ..)⟩
  obtain ⟨v,hv,ev,hs'⟩ := hs C hh
  exact ⟨v,hv,ev,hs'.imp_right mem_insert_of_mem⟩

theorem permit_tail (h : dropDelimited x = []) (he : CNF.eval τ (formula x) = true)
    (a d : ℕ) : Permit τ a (d+1) x := by
  by_cases hx : x = []
  · exact ⟨∅,by simp,by simp [hx,parse,frames_nil]⟩
  have hh : formula x = [clause (undelimit x)] := by
    rw [parse,frames_of_ne_nil hx,h,frames_nil]
    rfl
  obtain ⟨l,hl,he'⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp he (clause (undelimit x)) (by simp [hh]))
  refine ⟨{l.1},by simp,?_⟩
  rw [hh]
  intro C hC
  obtain rfl := List.mem_singleton.mp hC
  exact ⟨l,hl,he',Or.inr (mem_singleton_self _)⟩


end Interpolate

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
