module

public import QGCT.Cycles.SatCloudWeight

/-!
# One witness bit per nonredundant clause

Every accepting witness extends to an accepting subcube. A clause
retains its chosen satisfied literal when its first occurrence in
the assignment is fixed. No independence among these positions is
needed.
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

def Certificate (x : Word) (w : BitString n) (t : ℕ) :=
  ∃ idx : Fin t → Fin n, ∀ v : BitString n,
    (∀ i, v (idx i) = w (idx i)) → Relay.row n x v = true

theorem clause_certificate {x : Word} (hx : x.length = n) (H : CNF ℕ)
    (hs : H ⊆ formula x)
    (he : ∀ τ : ℕ → Bool, CNF.eval τ (formula x) = true ↔ CNF.eval τ H = true)
    (w : BitString n) (hw : Relay.row n x w = true) : Certificate x w H.length := by
  let τ (v : BitString n) := SAT.assignment (formula x) (List.ofFn v)
  have hh := (he (τ w)).mp hw
  have hl (i : Fin H.length) : ∃ l ∈ H.get i, Literal.eval (τ w) l = true :=
    List.any_eq_true.mp (List.all_eq_true.mp hh _ (List.get_mem _ _))
  choose l hl he' using hl
  have hv (i : Fin H.length) : (l i).1 ∈ (formula x).vars :=
    List.mem_map.mpr ⟨l i,List.mem_flatten.mpr ⟨H.get i,hs (List.get_mem _ _),hl i⟩,rfl⟩
  have ho := (occurrences x).trans hx.le
  have hi (i : Fin H.length) : (formula x).vars.idxOf (l i).1 < n :=
    (List.idxOf_lt_length_iff.mpr (hv i)).trans_le ho
  let idx : Fin H.length → Fin n := fun i => ⟨_,hi i⟩
  refine ⟨idx,fun v h => (he (τ v)).mpr (List.all_eq_true.mpr ?_)⟩
  intro C hc
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  refine List.any_eq_true.mpr ⟨l i,hl i,?_⟩
  have ht : τ v (l i).1 = τ w (l i).1 := by
    unfold τ
    rw [SAT.assignment,SAT.assignment,List.getD_eq_getElem _ _ (by rw [List.length_ofFn];exact hi i),
      List.getD_eq_getElem _ _ (by rw [List.length_ofFn];exact hi i),
      List.getElem_ofFn,List.getElem_ofFn]
    exact h i
  simpa only [Literal.eval,ht] using he' i

theorem Certificate.budget {x : Word} {w : BitString n} (h : Certificate x w t) :
    2^n ≤ Fintype.card (Accepted x n) * 2^t := by
  obtain ⟨idx,hidx⟩ := h
  let patch (v : BitString n) : BitString n :=
    fun i => if i ∈ Set.range idx then w i else v i
  have ok (v : BitString n) : Relay.row n x (patch v) = true :=
    hidx _ fun i => ite_eq_left (show idx i ∈ Set.range idx from ⟨i,rfl⟩)
  let encode : BitString n → Accepted x n × (Fin t → Bool) :=
    fun v => (⟨patch v,ok v⟩,v ∘ idx)
  have hi : Function.Injective encode := by
    intro v u e
    funext i
    by_cases h : i ∈ Set.range idx
    · obtain ⟨j,rfl⟩ := h
      exact congrFun (congrArg Prod.snd e) j
    have he : patch v i = patch u i := congrFun (congrArg (fun z => z.1.val) e) i
    simpa only [patch,ite_eq_right h] using he
  simpa only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,BitString,
    Fintype.card_fin] using Fintype.card_le_of_injective encode hi

def probe (m : ℕ) := reset ++ tailWord (m-23)

theorem probe_length (hm : 23 ≤ m) : (probe m).length = m := by
  rw [probe,List.length_append,reset_length,tail_length]
  omega

theorem probe_good (m : ℕ) : probe m ∈ sat.language :=
  (after_reset _).mpr ((semantics _).mpr ⟨fun _ => false,tail_eval _ _⟩)

def clauses (P : Word) (m : ℕ) := (core m (formula (P ++ reset))).length

theorem Preserve.certificate {P : Word} (h : Preserve P m) (hx : (P ++ probe m).length = n)
    (w : BitString n) (hw : Relay.row n (P ++ probe m) w = true) :
    Certificate (P ++ probe m) w (clauses P m) := by
  apply clause_certificate hx _ _ _ w hw
  · rw [probe,← List.append_assoc,reset_decode]
    exact fun C hC => List.mem_append_left _ (List.mem_filter.mp hC).1
  intro τ
  rw [probe,← List.append_assoc,reset_decode,CNF.eval_append,tail_eval,Bool.and_true]
  exact h.reduce τ

end Suffix

end CloudGeometry

end QGCT.Cycles
