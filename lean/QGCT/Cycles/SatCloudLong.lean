module

public import QGCT.Cycles.SatCloudProjection

/-!
# Clauses touching long addresses

After fixing every short name, a model costs only one more witness
bit per clause touching a long name. Each such clause contains a raw
address of length at least 8(a+1).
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

def far (a : ℕ) (C : Clause ℕ) := ∃ l ∈ C, 2^a ≤ l.1

def touching (a : ℕ) (φ : CNF ℕ) : CNF ℕ := φ.filter fun C => decide (far a C)

theorem far_weight {C : Clause ℕ} {a : ℕ} (h : far a C) : scale a ≤ weight C := by
  obtain ⟨l,hl,ha⟩ := h
  refine Nat.mul_le_mul_left _ ((Nat.lt_size.mpr ha).trans_le ?_)
  exact List.le_sum_of_mem (List.mem_map_of_mem (List.mem_map_of_mem hl))

theorem touching_weight (a : ℕ) (φ : CNF ℕ) :
    (touching a φ).length * scale a ≤ (φ.map weight).sum := by
  induction φ with
  | nil => simp [touching]
  | cons C φ ih =>
    rw [List.map_cons,List.sum_cons]
    unfold touching
    rw [List.filter_cons]
    by_cases h : far a C
    · rw [ite_eq_left (by simp [h]),List.length_cons,add_mul,one_mul,add_comm]
      exact Nat.add_le_add (far_weight h) ih
    rw [ite_eq_right (by simp [h])]
    exact ih.trans (Nat.le_add_left ..)

theorem touching_bound (a : ℕ) (P : Word) :
    (touching a (formula (P ++ reset))).length * scale a ≤ P.length+11 := by
  refine (touching_weight a _).trans ?_
  simpa only [List.length_append,reset_length] using weight_le (P ++ reset)

variable {x : Word} {a : ℕ} {v : ℕ}

def coord (hx : x.length = n) (hv : v ∈ (formula x).vars) : Fin n :=
  ⟨(formula x).vars.idxOf v,(List.idxOf_lt_length_iff.mpr hv).trans_le
    ((occurrences x).trans hx.le)⟩

theorem assignment_coord (hx : x.length = n) (hv : v ∈ (formula x).vars) (w : BitString n) :
    SAT.assignment (formula x) (List.ofFn w) v = w (coord hx hv) := by
  rw [SAT.assignment,List.getD_eq_getElem _ _ (by
    rw [List.length_ofFn]; exact (coord hx hv).isLt),List.getElem_ofFn]
  rfl

def assigned (x : Word) (n : ℕ) (τ : ℕ → Bool) : BitString n :=
  fun j => τ ((formula x).vars.getD j.val 0)

theorem assigned_coord (hx : x.length = n) (hv : v ∈ (formula x).vars) (τ : ℕ → Bool) :
    assigned x n τ (coord hx hv) = τ v := by
  have ht := List.idxOf_lt_length_iff.mpr hv
  unfold assigned coord
  rw [List.getD_eq_getElem _ _ ht]
  exact congrArg τ (List.idxOf_get ht)

def registers (hx : x.length = n) (a : ℕ) (i : Fin (2^a)) :=
  if h : i.val ∈ (formula x).vars then some (coord hx h) else none

theorem projected_of_model (hx : x.length = n) (φ : CNF ℕ)
    (hs : φ ⊆ formula x)
    (he : ∀ τ : ℕ → Bool, CNF.eval τ φ = true → CNF.eval τ (formula x) = true)
    {z : BitString (2^a)} {τ : ℕ → Bool} (hτ : CNF.eval τ φ = true)
    (hz : ∀ i : Fin (2^a), τ i.val = z i) :
    Projected x (registers hx a) (touching a φ).length z := by
  let H := touching a φ
  have hl (i : Fin H.length) : ∃ l ∈ H.get i, Literal.eval τ l = true :=
    List.any_eq_true.mp (List.all_eq_true.mp hτ _ (List.mem_filter.mp (List.get_mem H i)).1)
  choose l hl he' using hl
  have hv (C : Clause ℕ) (hC : C ∈ φ) (u : Literal ℕ) (hu : u ∈ C) :
      u.1 ∈ (formula x).vars :=
    List.mem_map.mpr ⟨u,List.mem_flatten.mpr ⟨C,hs hC,hu⟩,rfl⟩
  let idx : Fin H.length → Fin n := fun i =>
    coord hx (hv _ (List.mem_filter.mp (List.get_mem H i)).1 _ (hl i))
  refine ⟨assigned x n τ,idx,?_,?_⟩
  · intro i j hij
    unfold registers at hij
    split at hij
    · obtain rfl := Option.some.inj hij
      rw [assigned_coord,hz]
    contradiction
  intro w hA hI
  let σ := SAT.assignment (formula x) (List.ofFn w)
  refine he σ (List.all_eq_true.mpr ?_)
  intro C hC
  by_cases hh : far a C
  · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp
      (show C ∈ H from List.mem_filter.mpr ⟨hC,decide_eq_true hh⟩)
    have ha := hv _ hC _ (hl i)
    have hb : σ (l i).1 = τ (l i).1 := (assignment_coord hx ha w).trans
      ((hI i).trans (assigned_coord hx ha τ))
    refine List.any_eq_true.mpr ⟨l i,hl i,?_⟩
    simpa only [Literal.eval,hb] using he' i
  obtain ⟨u,hu,ht⟩ := List.any_eq_true.mp (List.all_eq_true.mp hτ _ hC)
  have ha := hv _ hC _ hu
  have hm : u.1 < 2^a := lt_of_not_ge fun hn => hh ⟨u,hu,hn⟩
  have hb : σ u.1 = τ u.1 := (assignment_coord hx ha w).trans
    ((hA ⟨u.1,hm⟩ _ (dite_eq_left ha)).trans (assigned_coord hx ha τ))
  refine List.any_eq_true.mpr ⟨u,hu,?_⟩
  simpa only [Literal.eval,hb] using ht

end Suffix

end CloudGeometry

end QGCT.Cycles
