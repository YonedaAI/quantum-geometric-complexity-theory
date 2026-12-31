module

public import QGCT.Gap.TupleCellsScale

/-!
# A symmetry and balance condition on whole collections of outputs

One label is true at every point. Above each assignment of
the old variables, each label occurs once. Address translations
act transitively, and none of the outputs is a free input.
The near-minimal price condition is a separate requirement.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Cells

open Slices
open PairTests.Isolation (Static)
open Sparse (Bound Transfer)

variable {f g : BooleanFunction n} {x : BitString n} {w a y : BitString k}


variable {j : ℕ}


structure Regular (V : Table (n+k) k) : Prop where
  total (z : BitString (n+k)) : ∃! w, V w z = true
  balanced (x : BitString n) (w : BitString k) : ∃! y, V w (Fin.append x y) = true
  shift (w a : BitString k) : V w ∘ toggle (fun i => a i ^^ w i) n = V a
  paid : Disjoint (Set.range V) (inputs _)

def Near (V : Table m k) (j : ℕ) := j * maximumPrice (Set.range V) ≤ (j+1:ℝ)*2^k

variable {V : Table (n+k) k}

theorem Regular.injective (h : Regular V) : Function.Injective V := by
  intro a b he
  obtain ⟨y,hy,_⟩ := h.balanced (fun _ => false) a
  exact (h.total _).unique hy (by rw [← he]; exact hy)

theorem Regular.card (h : Regular V) : (Set.range V).ncard = 2^k := by
  rw [Set.ncard_range_of_injective h.injective,Nat.card_eq_fintype_card,rows]

theorem Regular.assignment (h : Regular V) (x : BitString n) :
    ∃ e : Equiv.Perm (BitString k), ∀ w y, V w (Fin.append x y) = true ↔ e y = w := by
  have ht (y) := (h.total (Fin.append x y)).exists
  choose e he using ht
  have hi : Function.Injective e := by
    intro a b hab
    exact (h.balanced x (e a)).unique (he a) (hab.symm ▸ he b)
  let u := Equiv.ofBijective e (Finite.injective_iff_bijective.mp hi)
  refine ⟨u,fun w y => ⟨fun hy => (h.total _).unique (he y) hy,?_⟩⟩
  intro hy
  rw [← hy]
  exact he y

theorem Regular.thin (h : Regular V) : Sparse.Thin (Set.range V) 1 := by
  intro z
  obtain ⟨w,_,hw⟩ := h.total z
  have hi : {g ∈ Set.range V | g z = true} ⊆ {V w} := by
    rintro _ ⟨⟨a,rfl⟩,ha⟩
    exact congrArg V (hw a ha)
  exact (Set.ncard_mono hi).trans (Set.ncard_singleton _).le

theorem Regular.floor (h : Regular V) : (2:ℝ)^k ≤ maximumPrice (Set.range V) := by
  have hh := Terminal.base_price h.paid
  rwa [h.card,Nat.cast_pow,Nat.cast_ofNat] at hh

theorem Near.double {V : Table m k} (h : Near V j) (hj : 0 < j) :
    maximumPrice (Set.range V) ≤ 2*2^k := by
  have h₁ : (1:ℝ) ≤ j := by exact_mod_cast hj
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hj : (0:ℝ) < j)
  apply h.trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem regular (f : BooleanFunction n) (hk : 2 ≤ k) :
    Regular (cell (k:=k) f) := ⟨unique f,one f,transitive f,paid f hk⟩

theorem choice (hj : 0 < j) (f : BooleanFunction n) :
    let k := depth j f + depth j f
    Regular (cell (k:=k) f) ∧ Near (cell (k:=k) f) j := by
  have hd := depth_large hj f
  refine ⟨regular _ (by omega),?_⟩
  have hh := near hj f
  rw [mass_eq,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact hh

end Cells

end QGCT.Gap.Tuple