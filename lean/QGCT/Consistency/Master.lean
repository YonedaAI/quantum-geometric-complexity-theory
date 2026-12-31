module

public import QGCT.Consistency.Universal

/-!
# A tag with unrestricted suffixes

An alternate family spends m+1 address bits on each of r pins.
This places all its labels beyond the names of every raw suffix
of length m, even on malformed inputs. The verifier supports of
different tags remain disjoint over all suffixes simultaneously.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Master

variable {t : ℕ} {e : Bool}

def key (m : ℕ) (i : Fin r) := 2^m + i.val

def pin (m : ℕ) (u : BitString r) (i : Fin r) : Clause ℕ := [(key m i,u i)]

def form (m : ℕ) (u : BitString r) : Formula := (List.finRange r).map (pin m u)

def stamp (m : ℕ) (u : BitString r) : Word := encCNF (form m u)

def length (m r : ℕ) := r*(8*m+19) + m

theorem code_size (u : BitString r) (hr : r ≤ 2^m) :
    (stamp m u).length = r*(8*m+19) := by
  have hp (i : Fin r) : (encCNF [pin m u i]).length = 8*m+19 := by
    change (encCNF (atom (number (d := m) ⟨i.val,i.isLt.trans_le hr⟩) (u i))).length = _
    rw [atom_length,number_length]
    omega
  have hx (s : List (Fin r)) : (encCNF (s.map (pin m u))).length = s.length*(8*m+19) := by
    induction s with
    | nil => rw [List.length_nil,zero_mul]; rfl
    | cons i s ih =>
      rw [List.map_cons,← List.singleton_append,concat,List.length_append,hp,ih,
        List.length_cons,Nat.succ_mul s.length,Nat.add_comm]
  rw [stamp,form,hx,List.length_finRange]

theorem size (u : BitString r) (hr : r ≤ 2^m) (hx : x.length = m) :
    (stamp m u ++ x).length = length m r := by rw [List.length_append,code_size u hr,hx,length]

theorem values (m : ℕ) (u : BitString r) (τ : ℕ → Bool) :
    (form m u).eval τ = true ↔ ∀ i, τ (key m i) = u i := by
  rw [CNF.eval_eq_true_iff]
  simp [form,pin,Clause.eval,Literal.eval]

theorem transparent (u : BitString r) (hx : x.length = m) :
    stamp m u ++ x ∈ Prefix.sat.language ↔ x ∈ Prefix.sat.language := by
  rw [semantics,semantics,stamp,Relay.read_prefix]
  simp only [CNF.eval_append,Bool.and_eq_true,values]
  constructor
  · rintro ⟨τ,_,hτ⟩
    exact ⟨τ,hτ⟩
  rintro ⟨τ,hτ⟩
  let σ (v : ℕ) := if h : ∃ a : Fin r, key m a = v then u h.choose else τ v
  refine ⟨σ,fun a => ?_,?_⟩
  · have he : ∃ a' : Fin r, key m a' = key m a := ⟨a,rfl⟩
    rw [show σ (key m a) = u he.choose by simp [σ,he]]
    exact congrArg u (Fin.ext (Nat.add_left_cancel he.choose_spec))
  refine (CNF.eval_congr (σ := σ) ?_).trans hτ
  intro v hv
  have hh := Relay.fresh hv
  rw [hx] at hh
  apply dite_eq_right_iff.mpr
  rintro ⟨i,hi⟩
  unfold key at hi
  omega

theorem slots (m : ℕ) (u : BitString r) :
    (form m u).vars = (List.finRange r).map (key m) := by
  unfold form CNF.vars
  induction List.finRange r with
  | nil => rfl
  | cons i s ih => simp [pin] at ih ⊢; exact ih

theorem read (u : BitString r) {w : BitString n}
    (hh : Relay.row n (stamp m u ++ x) w = true) (i : Fin r) :
    (List.ofFn w).getD (((List.finRange r).map (key m)).idxOf (key m i)) false = u i := by
  let τ := SAT.assignment (formula (stamp m u ++ x)) (List.ofFn w)
  change CNF.eval τ (formula (stamp m u ++ x)) = true at hh
  rw [stamp,Relay.read_prefix,CNF.eval_append,Bool.and_eq_true,values] at hh
  have hl : (formula (stamp m u ++ x)).vars.idxOf (key m i) =
      ((List.finRange r).map (key m)).idxOf (key m i) := by
    rw [stamp,Relay.read_prefix]
    have he (φ ψ : Formula) : (φ ++ ψ : Formula).vars = φ.vars ++ ψ.vars := by
      simp [CNF.vars]
    rw [he,slots,List.idxOf_append_of_mem (by simp)]
  rw [← hl]
  exact hh.1 i

theorem disjoint {w : BitString n} (hu : Relay.row n (stamp m u ++ x) w = true)
    (hv : Relay.row n (stamp m v ++ y) w = true) : u = v :=
  funext fun i => (read u hu i).symm.trans (read v hv i)


end Master

end Locks

end QGCT.Consistency
