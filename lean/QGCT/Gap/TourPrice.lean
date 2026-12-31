module

public import QGCT.Gap.TourReads

/-!
# Charging a set of outputs independently of the tournament tests

A nonconstant output which cannot be made by a gate with a direct
projection as one of its arguments always inherits its visible
changes from previously charged non-input wires.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Tournament

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin n}

structure Guarded (S : Pool n) : Prop where
  noninput : ∀ f ∈ S, f ∉ inputs n
  parents : ∀ (o : Op) (v : Fin (signature.Arity o) → BooleanFunction n),
    applyGate o v ∈ S → (∃ x y, applyGate o v x ≠ applyGate o v y) → ∀ i, v i ∉ inputs n

theorem guarded (hp : ∀ f ∈ S, f (fun _ => false) = true)
    (hn : ∀ f ∈ S, f (fun _ => true) = false)
    (hw : ∀ f ∈ S, ∀ i, f ≠ fun x => !(x i)) : Guarded S := by
  constructor
  · rintro _ hf ⟨i,rfl⟩
    exact Bool.false_ne_true (hp _ hf)
  intro o v hf _
  cases o with
  | const _ => exact fun i => Fin.elim0 i
  | not =>
    intro i hi
    have hu : i = 0 := Subsingleton.elim (α:=Fin 1) i 0
    subst i
    obtain ⟨j,he⟩ := hi
    apply hw _ hf j
    funext x
    exact congrArg Bool.not (congrFun he.symm x)
  | and =>
    intro i hi
    have he : (v 0 (fun _ => false) && v 1 (fun _ => false)) = true := hp _ hf
    obtain ⟨j,hj⟩ := hi
    have hi : v i (fun _ => false) = false := congrFun hj.symm _
    have ht : i = 0 ∨ i = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i
    rcases ht with rfl|rfl <;> simp [hi] at he
  | or =>
    intro i hi
    have he : (v 0 (fun _ => true) || v 1 (fun _ => true)) = false := hn _ hf
    obtain ⟨j,hj⟩ := hi
    have hi : v i (fun _ => true) = true := congrFun hj.symm _
    have ht : i = 0 ∨ i = 1 := (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i
    rcases ht with rfl|rfl <;> simp [hi] at he

namespace Tests

variable (A : Tests n)

theorem paid (p : Guarded S) (T : Pool n) (o : Op)
    (v : Fin (signature.Arity o) → BooleanFunction n) (hv : ∀ i, v i ∈ T)
    (hf : applyGate o v ∈ S) :
    (tags A.Read (insert (applyGate o v) T)).card ≤ (tags A.Read T).card := by
  apply tags_saved
  intro i hi
  by_contra hn
  apply hi.2
  have he : (fun j => v j (A.low i)) = (fun j => v j (A.high i)) := by
    funext j
    by_contra hh
    exact hn (mem_tags.mpr ⟨v j,hv j,p.parents o v hf ⟨_,_,hi.2⟩ j,hh⟩)
  exact congrArg (interpretation o) he

def price (p : Guarded S) : SubmodPrice n 1 where
  value T := (tags A.Read T).card + (tags (target S) T).card
  mono _ _ he := Nat.add_le_add (card_le_card (tags_mono _ he)) (card_le_card (tags_mono _ he))
  free := by
    rw [tags_free (R:=A.Read) fun _ _ hf h => h.1 hf,
      tags_free (R:=target S) fun _ _ hf h => p.noninput _ h.1 (h.2.symm ▸ hf)]
    simp
  submod T U := by linarith only [tags_square A.Read T U,tags_square (target S) T U]
  step T o v hv := by
    by_cases hf : applyGate o v ∈ S
    · have h₁ := A.paid p T o v hv hf
      have h₂ := target_step S T (applyGate o v)
      omega
    have h₁ := A.gate T o v hv
    have h₂ := target_saved (T:=T) hf
    omega

theorem full (p : Guarded S) :
    (A.price p).value S = Nat.card S + (tags A.Read S).card := by
  rw [price]
  simp only [target_full,Nat.add_comm]

end Tests

end QGCT.Gap.Library.Tournament
