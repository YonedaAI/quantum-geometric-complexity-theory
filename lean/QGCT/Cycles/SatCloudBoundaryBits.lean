module

public import QGCT.Cycles.SatCloudEight

/-!
# Almost every raw position can change satisfiability

A change to one of the eight data positions kills the affected clause
immediately. A change to its terminating delimiter leaves a short
contradictory frame in the next block. Only the last bit is exempt.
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


open QGCT.Deletion (formula parse clause lit semantics)
variable {b t : ℕ}

def toggle (x : Word) (j : ℕ) := x.modify j Bool.not

theorem toggle_length (x : Word) (j : ℕ) : (toggle x j).length = x.length :=
  List.length_modify ..

theorem toggle_append (x y : Word) (j : ℕ) :
    toggle (x ++ y) (x.length+j) = x ++ toggle y j := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.length_cons,Nat.succ_add,List.cons_append,List.cons_append,← ih]
    rfl

theorem toggle_edge {x : Word} {j : ℕ} (hj : j < x.length) : Edge x (toggle x j) := by
  refine ⟨x.take j,x.drop (j+1),x[j],?_,List.modify_eq_take_cons_drop hj⟩
  rw [← List.drop_eq_getElem_cons hj,List.take_append_drop]

theorem tile_toggle (x : Word) (i : Fin 8) :
    toggle (tile aim ++ x) i.val = tile (flip i aim) ++ x := by
  fin_cases i <;> rfl

theorem broken_delimiter (x : Word) :
    [(0,false)] ∈ formula (toggle (tile aim ++ (tile aim ++ x)) 8) := by
  let z := toggle (tile aim ++ (tile aim ++ x)) 8
  have hd : dropDelimited z = [true,true,true,true,false] ++ x := rfl
  have hz : z ≠ [] := by
    intro he
    have hl := toggle_length (tile aim ++ (tile aim ++ x)) 8
    rw [show toggle _ _ = [] from he] at hl
    simp [tile] at hl
  change _ ∈ formula z
  rw [parse,frames_of_ne_nil hz,hd,List.map_cons]
  apply List.mem_cons_of_mem
  rw [frames_of_ne_nil (by simp),List.map_cons]
  have hc : clause (undelimit ([true,true,true,true,false] ++ x)) = [(0,false)] := by
    change clause [true,true] = _
    rw [clause,frame_head]
    simp only [dropDelimited_true_cons_cons,dropDelimited_nil,frames_nil,List.map_cons,
      List.map_nil]
    rfl
  rw [hc]
  exact List.mem_cons_self

def tower : ℕ → Word
  | 0 => []
  | t+1 => tile aim ++ tower t

theorem on_tower (d a t : ℕ) : tiles (on d) a t = tower t := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih => rw [tiles,adjust_on,ih,tower]

theorem tower_length (t : ℕ) : (tower t).length = 9*t := by
  rw [← on_tower 0 0 t,tiles_length]

theorem tower_dark (τ : ℕ → Bool) (h₀ : τ 0 = true) (h₁ : τ 1 = true)
    (t j : ℕ) (hj : j+1 < 9*t) :
    CNF.eval τ (formula (toggle (tower t) j)) ≠ true := by
  induction t generalizing j with
  | zero => omega
  | succ t ih =>
    rw [tower]
    intro he
    by_cases h : j < 8
    · let i : Fin 8 := ⟨j,h⟩
      rw [tile_toggle (tower t) i,tile_check _ _ _ h₀ h₁] at he
      exact flip_ne i aim he.1
    by_cases h' : j = 8
    · subst j
      cases t with
      | zero => omega
      | succ t =>
        rw [tower,CNF.eval_eq_true_iff] at he
        have hh := he _ (broken_delimiter (tower t))
        simp [Clause.eval,Literal.eval,h₀] at hh
    rw [show j = (tile aim).length + (j-9) by change j = 9 + (j-9);omega,
      toggle_append,tile_check _ _ _ h₀ h₁] at he
    exact ih (j-9) (by omega) he.2


theorem needle_toggle (b p q t : ℕ) (u : BitString r) (j : ℕ) (hj : j+1 < 9*t) :
    toggle (needle b p q t u) ((header b p q u).length+j) ∉ sat.language := by
  rw [needle,on_tower,toggle_append,semantics]
  rintro ⟨τ,hτ⟩
  rw [header_prefix,CNF.eval_append,Bool.and_eq_true,CNF.eval_append,Bool.and_eq_true] at hτ
  obtain ⟨h₀,h₁⟩ := header_fixes _ _ _ hτ.1.2
  exact tower_dark τ h₀ h₁ t j hj hτ.2

theorem header_injective (b p q : ℕ) :
    Function.Injective (fun u : BitString r => header b p q u) := by
  intro u v he
  have hc := congrArg cnfDecoder.decode he
  dsimp only [header] at hc
  rw [packed_decode,packed_decode] at hc
  have hp : pins b u = pins b v := List.append_cancel_right hc
  let τ := fun a : ℕ => if h : a-2^b < r then u ⟨a-2^b,h⟩ else true
  have ha (j : Fin r) : τ (2^b+j.val) = u j := by simp [τ]
  have hh : CNF.eval τ (pins b u) = true :=
    (eval_series ..).mpr (fun j => (eval_atom ..).mpr (ha j))
  rw [hp,pins,eval_series] at hh
  exact funext fun i => (ha i).symm.trans ((eval_atom ..).mp (hh i))

end CloudGeometry

end QGCT.Cycles
