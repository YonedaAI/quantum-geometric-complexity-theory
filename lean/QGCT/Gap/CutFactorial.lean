module

public import QGCT.Gap.CutSymmetry
public import QGCT.Gap.Singleton

/-!
# A factorial-sized family of unrestricted singleton gaps

At every arity n ≥ 7 there are at least n! / 7! distinct monotone
functions using all inputs whose ordinary gate cost is n+3 and
whose two-copy batch saves at least one gate. Each function has
exactly the same savings as the seven-input example at every batch
size and with every number of reusable auxiliary pools.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support

variable {m n : ℕ} {ρ : BitString m → BitString n}
  {S T : Pool n} {f g h : BooleanFunction n} {i j : Fin n}

open FourCube

theorem seven_uses : UsesEveryBit seven := by
  have h : ∀ i : Fin 7, ∃ j : Fin 7,
      seven (Function.update (unit j) i (!(unit j i))) ≠ seven (unit j) := by decide
  intro i
  obtain ⟨j,hj⟩ := h i
  exact ⟨unit j,hj⟩

theorem seven_escapes (a : Bool) : Escapes a seven := by
  have h : ∀ (a : Bool) (i : Fin 7) (b : Bool),
      seven (Function.update (fun _ => !a) i b) = !a := by decide
  intro i b
  exact ⟨Function.update (fun _ => !a) i b,by simp,h a i b⟩

theorem seven_monotone : Monotone seven := by
  have and_le : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a && b) ≤ (c && d) := by decide
  have or_le : ∀ a b c d : Bool, a ≤ c → b ≤ d → (a || b) ≤ (c || d) := by decide
  intro x y h
  rw [seven_apply,seven_apply]
  exact or_le _ _ _ _ (or_le _ _ _ _
    (and_le _ _ _ _ (h 3) (or_le _ _ _ _ (or_le _ _ _ _ (h 6) (h 1)) (h 2)))
    (and_le _ _ _ _ (h 4) (or_le _ _ _ _ (or_le _ _ _ _ (h 6) (h 0)) (h 2))))
    (and_le _ _ _ _ (h 5) (or_le _ _ _ _ (or_le _ _ _ _ (h 6) (h 0)) (h 1)))

structure Family (a : Bool) (f : BooleanFunction n) : Prop where
  mono : Monotone f
  uses : UsesEveryBit f
  onto : Function.Surjective f
  escapes : Escapes a f
  shift : Shift {seven} {f} (n-7)

theorem seven_member (a : Bool) : Family a seven :=
  ⟨seven_monotone,seven_uses,essential_surjective (by decide) seven_uses,
    seven_escapes a,Shift.refl _⟩

theorem Family.more {a : Bool} (hf : Family a f) (hn : 7 ≤ n) (l : Fin (n+1)) :
    Family (!a) (place a l f) := by
  refine ⟨relabel_mono _ (pad_mono _ hf.mono),
    relabel_uses _ (pad_essential _ (by omega) hf.uses),
    relabel_onto _ (pad_onto _ hf.onto),relabel_escape _ (pad_escape _ hf.onto),?_⟩
  rw [show n+1-7 = n-7+1 by omega]
  exact hf.shift.trans (place_exact _ _ hf.onto)

abbrev Members (n : ℕ) (a : Bool) := {f : BooleanFunction n // Family a f}

theorem members_step (hn : 7 ≤ n) (a : Bool) :
    (n+1)*Fintype.card (Members n a) ≤ Fintype.card (Members (n+1) (!a)) := by
  let v : Fin (n+1) × Members n a → Members (n+1) (!a) :=
    fun p => ⟨_,p.2.property.more hn p.1⟩
  have hv : Function.Injective v := by
    intro p q he
    obtain ⟨h₁,h₂⟩ := place_unique p.2.property.escapes (congrArg Subtype.val he)
    exact Prod.ext h₁ (Subtype.ext h₂)
  simpa only [Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective v hv

theorem factorial (hn : 7 ≤ n) (a : Bool) :
    n.factorial ≤ Nat.factorial 7 * Fintype.card (Members n a) := by
  induction n,hn using Nat.le_induction generalizing a with
  | base =>
    have h : Nonempty (Members 7 a) := ⟨seven,seven_member a⟩
    exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  | succ n hn ih =>
    have hu := members_step hn (!a)
    rw [Bool.not_not] at hu
    rw [Nat.factorial_succ]
    apply (Nat.mul_le_mul_left _ (ih (!a))).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hu

def Strict (f : BooleanFunction n) : Prop :=
  Monotone f ∧ UsesEveryBit f ∧ complexity interpretation (single f) = n+3 ∧
    (∀ N, batchCost {f} N + N/2 ≤ N*(n+3)) ∧
    maximumPrice {f} ≤ n + (5:ℝ)/2

theorem seven_many (N : ℕ) : batchCost {seven} N + N/2 ≤ N*10 := by
  have h := (produces_iff.mp (batchCost_spec {seven} 2)).smul (N/2)
  rw [smul_smul,smul_smul] at h
  have e := batchCost_le (produces_iff.mpr h)
  have ht := batchCost_subadd {seven} (N/2*2) (N%2)
  rw [Nat.div_add_mod' N 2] at ht
  have hu := batchCost_upper {seven} (N%2)
  rw [seven_poolCost] at hu
  have hh := Nat.mul_le_mul_left (N/2) seven_batch
  omega

theorem Family.strict {a : Bool} (hf : Family a f) (hn : 7 ≤ n) : Strict f := by
  refine ⟨hf.mono,hf.uses,?_,fun N => ?_,?_⟩
  · rw [← Lift.cost_single,hf.shift.ordinary,seven_poolCost]
    omega
  · rw [hf.shift.batch]
    have he : N*(n+3) = N*10+N*(n-7) := by rw [← Nat.mul_add]; congr 1; omega
    have := seven_many N
    omega
  rw [hf.shift.price,Nat.cast_sub hn]
  linarith only [seven_price]

theorem strict_factorial (hn : 7 ≤ n) :
    n.factorial ≤ Nat.factorial 7 * Fintype.card {f : BooleanFunction n // Strict f} := by
  let v : Members n false → {f : BooleanFunction n // Strict f} :=
    fun p => ⟨p.val,p.property.strict hn⟩
  exact (factorial hn false).trans (Nat.mul_le_mul_left _
    (Fintype.card_le_of_injective v (fun _ _ he => Subtype.ext (Subtype.mk.inj he))))

end QGCT.Gap.Slices.Cut
