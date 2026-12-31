module

public import QGCT.Consistency.Locks

/-!
# Freshness on the actual comparison blocks

The tags lie strictly between the fixed guard names and the two
long data names. They preserve all answers on the comparison
block, independently of the tag value.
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

theorem sat (u : BitString r) (h : ∀ a : Fin r, slot a ∉ (formula x).vars) :
    code u ++ x ∈ Prefix.sat.language ↔ x ∈ Prefix.sat.language := by
  rw [semantics,semantics,code,Relay.read_prefix]
  simp only [CNF.eval_append,Bool.and_eq_true,lock_values]
  constructor
  · rintro ⟨τ,_,hτ⟩
    exact ⟨τ,hτ⟩
  rintro ⟨τ,hτ⟩
  let σ (v : ℕ) := if h : ∃ a : Fin r, slot a = v then u h.choose else τ v
  refine ⟨σ,fun a => ?_,?_⟩
  · have he : ∃ a' : Fin r, slot a' = slot a := ⟨a,rfl⟩
    rw [show σ (slot a) = u he.choose by simp [σ,he]]
    exact congrArg u (slot_injective he.choose_spec)
  refine (CNF.eval_congr (σ := σ) ?_).trans hτ
  intro v hv
  exact dite_eq_right_iff.mpr (fun ⟨a,ha⟩ => False.elim (h a (ha.symm ▸ hv)))

theorem separated (hd : r.size+3 ≤ d) (hx : x ∈ block p i l) (a : Fin r) :
    slot a ∉ (formula x).vars := by
  have h₁ := big a
  have h₂ : slot a < number i := (small a hd).trans_le (Nat.le_add_right _ _)
  have h₃ : slot a < number l := (small a hd).trans_le (Nat.le_add_right _ _)
  have hp (p : ℕ) : slot a ∉ (pad p).vars := by
    induction p with
    | zero => simp [pad,CNF.vars]
    | succ p ih =>
      change slot a ∉ CNF.vars ([(0,true)] :: pad p)
      simp [CNF.vars,show slot a ≠ 0 by omega] at ih ⊢
      exact ih
  have hg := hp p
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl
  all_goals simp [top,yes,no,decode_entry,CNF.vars,rest,lock,tag,atom] at hg ⊢
  all_goals repeat' first | exact hg | constructor | omega

theorem compared (u : BitString r) (hd : r.size+3 ≤ d) (p : ℕ) (i l : Name d) :
    entry (code u ++ top) p i l ∈ Prefix.sat.language ↔ i ≠ l := by
  rw [show entry (code u ++ top) p i l = code u ++ entry top p i l by
    simp [entry,List.append_assoc]]
  exact (sat u (separated (p := p) (i := i) (l := l) hd (by simp [block]))).trans
    (top_correct p (by omega) i l)

theorem span_locked (u : BitString r) (p : ℕ) (i l : Name d) :
    (entry (code u ++ top) p i l).length = extent r+80+span d p := by
  rw [Frame.length,List.length_append,code_size,top_size]


end Locks

end QGCT.Consistency
