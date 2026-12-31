module

public import QGCT.Consistency.Decode

/-!
# Satisfiability with a movable block of fresh pins

The position of the block can depend on the two chosen data
coordinates. For fixed data bits the formula preceding it is
independent of the tag. The same witness therefore cannot verify
two different tags even when the block is placed in the middle.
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

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


abbrev Assignment := ℕ → Bool

def Plain (x : Word) (P : Assignment → Prop) :=
  ∃ φ, Closed x φ ∧ ∀ τ, CNF.eval τ φ = true ↔ P τ

def Tagged (X : BitString r → Word) (P : Assignment → Prop) :=
  ∃ φ ψ : Formula, (∀ u, Closed (X u) (φ ++ locks u ++ ψ)) ∧
    ∀ τ, (CNF.eval τ φ = true ∧ CNF.eval τ ψ = true) ↔ P τ

variable {P R : Assignment → Prop} {X : BitString r → Word}

theorem Plain.append (h : Plain x P) (g : Plain y R) :
    Plain (x ++ y) (fun τ => P τ ∧ R τ) := by
  obtain ⟨φ,hx,h⟩ := h
  obtain ⟨ψ,hy,g⟩ := g
  exact ⟨_,hx.append hy,fun τ => by rw [CNF.eval_append,Bool.and_eq_true,h,g]⟩

theorem Plain.congr (h : Plain x P) (he : ∀ τ, P τ ↔ R τ) : Plain x R := by
  obtain ⟨φ,hx,h⟩ := h
  exact ⟨_,hx,fun τ => (h τ).trans (he τ)⟩

theorem Tagged.insert (r : ℕ) : Tagged (@code r) (fun _ => True) :=
  ⟨[],[],fun u => by simpa [code] using Closed.canonical (locks u),by simp⟩

theorem Tagged.prepend (h : Tagged X P) (g : Plain x R) :
    Tagged (fun u => x ++ X u) (fun τ => R τ ∧ P τ) := by
  obtain ⟨φ,ψ,hx,h⟩ := h
  obtain ⟨ρ,hy,g⟩ := g
  refine ⟨ρ ++ φ,ψ,fun u => ?_,fun τ => ?_⟩
  · simpa only [List.append_assoc] using hy.append (hx u)
  rw [CNF.eval_append,Bool.and_eq_true,and_assoc,g,h]

theorem Tagged.append (h : Tagged X P) (g : Plain x R) :
    Tagged (fun u => X u ++ x) (fun τ => P τ ∧ R τ) := by
  obtain ⟨φ,ψ,hx,h⟩ := h
  obtain ⟨ρ,hy,g⟩ := g
  refine ⟨φ,ψ ++ ρ,fun u => ?_,fun τ => ?_⟩
  · simpa only [List.append_assoc] using (hx u).append hy
  rw [CNF.eval_append,Bool.and_eq_true,←and_assoc,g,h]

theorem Tagged.congr (h : Tagged X P) (he : ∀ τ, P τ ↔ R τ) : Tagged X R := by
  obtain ⟨φ,ψ,hx,h⟩ := h
  exact ⟨φ,ψ,hx,fun τ => (h τ).trans (he τ)⟩

theorem Tagged.separate (h : Tagged X P) {w : BitString m}
    (hu : Relay.row m (X u) w = true) (hv : Relay.row m (X v) w = true) : u = v := by
  obtain ⟨φ,ψ,hx,_⟩ := h
  have eq (a : BitString r) : (formula (X a)).vars =
      φ.vars ++ (List.finRange r).map slot ++ ψ.vars := by
    have hg (φ ψ : Formula) : (φ ++ ψ : Formula).vars = φ.vars ++ ψ.vars := by
      simp [CNF.vars]
    rw [(hx a).read,hg,hg,slots]
  have he (a : BitString r) (ha : Relay.row m (X a) w = true) (i : Fin r) :
      (List.ofFn w).getD ((φ.vars ++ (List.finRange r).map slot ++ ψ.vars).idxOf (slot i)) false =
        a i := by
    let τ := SAT.assignment (formula (X a)) (List.ofFn w)
    change CNF.eval τ (formula (X a)) = true at ha
    rw [(hx a).read,CNF.eval_append,CNF.eval_append,Bool.and_eq_true,Bool.and_eq_true,
      lock_values] at ha
    rw [← eq a]
    exact ha.1.2 i
  exact funext fun i => (he u hu i).symm.trans (he v hv i)

def Agrees (τ σ : Assignment) := ∀ i < 4, τ i = σ i

theorem extend (u : BitString r) (σ : Assignment) :
    ∃ τ, Agrees τ σ ∧ ∀ i, τ (slot i) = u i := by
  let τ (v : ℕ) := if h : ∃ a : Fin r, slot a = v then u h.choose else σ v
  refine ⟨τ,fun i hi => ?_,fun i => ?_⟩
  · exact dite_eq_right fun ⟨a,ha⟩ => (big a).not_ge (by omega)
  have he : ∃ a : Fin r, slot a = slot i := ⟨i,rfl⟩
  rw [show τ (slot i) = u he.choose by simp [τ,he]]
  exact congrArg u (slot_injective he.choose_spec)

theorem Tagged.correct (h : Tagged X P) (u : BitString r) {q : Prop}
    (hn : ∀ τ, P τ → q) (hs : q → ∃ σ, ∀ τ, Agrees τ σ → P τ) :
    X u ∈ Prefix.sat.language ↔ q := by
  obtain ⟨φ,ψ,hx,h⟩ := h
  rw [semantics,(hx u).read]
  simp only [CNF.eval_append,Bool.and_eq_true,lock_values]
  constructor
  · rintro ⟨τ,⟨ha,_⟩,hb⟩
    exact hn τ ((h τ).mp ⟨ha,hb⟩)
  intro hh
  obtain ⟨σ,hσ⟩ := hs hh
  obtain ⟨τ,hτ,hg⟩ := extend u σ
  obtain ⟨ha,hb⟩ := (h τ).mpr (hσ τ hτ)
  exact ⟨τ,⟨ha,hg⟩,hb⟩

end Window

end Locks

end QGCT.Consistency
