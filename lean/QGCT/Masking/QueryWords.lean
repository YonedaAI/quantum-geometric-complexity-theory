module

public import QGCT.Masking.QueryExperiment

/-!
# Reversible query words and exact query accounting

An abstract word may contain arbitrary fixed unitaries between oracle
calls. Reversing a word preserves its query count for involutory
oracles. A word acting on a reachable state yields a reachable state
in the original queryRun model, with exactly the sum of the counts.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum

namespace Coherent

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev Gate (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H ≃ₗᵢ[ℂ] H

def Reaches (O : X → Gate H) (k : ℕ) (y : X → H) : Prop :=
  ∃ x : H, ‖x‖ = 1 ∧ ∃ U : ℕ → Gate H, ∀ h, queryRun x U (O h) k = y h

inductive Word (O : X → Gate H) : ℕ → (X → Gate H) → Prop
  | fixed (V : Gate H) : Word O 0 (fun _ => V)
  | read : Word O 1 O
  | append {s t : ℕ} {V W : X → Gate H} (a : Word O s V) (b : Word O t W) :
      Word O (s+t) (fun h => (V h).trans (W h))

variable {O : X → Gate H} {k t : ℕ} {V W : X → Gate H} {y : X → H}

theorem Reaches.start (O : X → Gate H) (x : H) (hx : ‖x‖ = 1) :
    Reaches O 0 (fun _ => x) := ⟨x,hx,fun _ => ident H,fun _ => rfl⟩

theorem run_update (x : H) (U : ℕ → Gate H) (V P : Gate H) (k : ℕ) :
    queryRun x (Function.update U k V) P k = queryRun x U P k := by
  suffices ∀ t ≤ k, queryRun x (Function.update U k V) P t = queryRun x U P t from
    this k le_rfl
  intro t
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    intro ht
    rw [queryRun,queryRun,Function.update_of_ne (by omega : t ≠ k),ih (by omega)]

theorem Reaches.apply (h : Reaches O k y) (P : Gate H) :
    Reaches O k (fun u => P (y u)) := by
  obtain ⟨x,hx,U,hu⟩ := h
  cases k with
  | zero =>
    refine ⟨P x,(P.norm_map _).trans hx,U,fun u => ?_⟩
    dsimp only
    rw [← hu u]
    rfl
  | succ k =>
    refine ⟨x,hx,Function.update U k ((U k).trans P),fun u => ?_⟩
    dsimp only
    rw [← hu u,queryRun,queryRun,Function.update_self,run_update]
    rfl

theorem Reaches.read (h : Reaches O k y) :
    Reaches O (k+1) (fun u => O u (y u)) := by
  obtain ⟨x,hx,U,hu⟩ := h
  refine ⟨x,hx,Function.update U k (ident H),fun u => ?_⟩
  dsimp only
  rw [← hu u,queryRun,Function.update_self,run_update]
  rfl

theorem Word.reaches (hw : Word O t V) (h : Reaches O k y) :
    Reaches O (k+t) (fun u => V u (y u)) := by
  induction hw generalizing y k with
  | fixed P => exact h.apply P
  | read => exact h.read
  | append a b ih₁ ih₂ =>
    rw [← Nat.add_assoc]
    exact ih₂ (ih₁ h)

theorem Word.inverse (hw : Word O t V) (ho : ∀ u, Function.Involutive (O u)) :
    Word O t (fun u => (V u).symm) := by
  induction hw with
  | fixed P => exact .fixed P.symm
  | read =>
    have he : (fun u => (O u).symm) = O := by
      funext u
      apply LinearIsometryEquiv.ext
      intro x
      exact (O u).injective (by rw [LinearIsometryEquiv.apply_symm_apply,ho u x])
    rw [he]
    exact .read
  | append a b ih₁ ih₂ =>
    rw [Nat.add_comm]
    exact ih₂.append ih₁

def evolve (U : ℕ → Gate H) (P : Gate H) : ℕ → Gate H
  | 0 => ident H
  | k+1 => ((evolve U P k).trans P).trans (U k)

theorem evolve_apply (x : H) (U : ℕ → Gate H) (P : Gate H) (k : ℕ) :
    evolve U P k x = queryRun x U P k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [queryRun,evolve,LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply,ih]

theorem Word.evolve (O : X → Gate H) (U : ℕ → Gate H) (t : ℕ) :
    Word O t (fun u => Coherent.evolve U (O u) t) := by
  induction t with
  | zero => exact .fixed _
  | succ t ih => exact (ih.append .read).append (.fixed (U t))

end Coherent

end QGCT.Masking
