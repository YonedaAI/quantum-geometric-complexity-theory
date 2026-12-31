module

public import QGCT.Masking.QueryVectorMatchDictionary

/-!
# Reading a variable site from either side of a matched dictionary
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}
open QGCT.Langlands.Arithmetic

namespace Fiber

variable {I : Type*} {N : ℕ}

local notation "R" => (I → BitString n)

abbrev Constraints (n m : ℕ) := (Fin n → Fin m) × (Bool → Fin m → Bool)

def accepts (Y : Dictionary w k) (C : Constraints n (w+k)) (x : BitString n)
    (z : BitString w) :=
  (∀ j, Y.val z (C.1 j) = x j) ∧ (∀ b l, C.2 b l = true → Y.val z l = b)

def select (Y : Dictionary w k) (C : Constraints n (w+k)) (x : BitString n) :=
  if h : ∃ z, accepts Y C x z then Classical.choose h else origin w

theorem constraints (Y : Dictionary w k) (a : I → Fin n → Fin (w+k))
    (i : I) (u : R) :
    ∃ C : Constraints n (w+k), ∀ x z, accepts Y C x z ↔ panel Y a z = line i u x := by
  let e := fun b l => decide (∃ t j, t ≠ i ∧ a t j = l ∧ u t j = b)
  refine ⟨(a i,e),fun x z => ?_⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    funext t j
    by_cases ht : t=i
    · subst t
      rw [line_at]
      exact h₁ j
    rw [line_off _ _ ht]
    exact h₂ (u t j) (a t j) (decide_eq_true ⟨t,j,ht,rfl,rfl⟩)
  intro h
  constructor
  · intro j
    change panel Y a z i j = _
    rw [h,line_at]
  intro b l hl
  obtain ⟨t,j,ht,rfl,rfl⟩ := of_decide_eq_true (show e b l = true from hl)
  change panel Y a z t j = _
  rw [h,line_off _ _ ht]

theorem Matched.read {i : I} {u : R} {v : BitString n → R} {Y : Dictionary w k}
    (hm : Matched (line i u) v Y) :
    ∃ (C : Constraints n (w+k)) (b : I → Fin n → Fin (w+k)),
      ∀ x, panel Y b (select Y C x) = v x := by
  obtain ⟨a,b,ha,hb⟩ := hm
  obtain ⟨C,hC⟩ := constraints Y a i u
  refine ⟨C,b,fun x => ?_⟩
  obtain ⟨z,hz⟩ := ha x
  have he : ∃ z, accepts Y C x z := ⟨z,(hC _ _).mpr hz⟩
  rw [select,dite_eq_left he]
  exact (hb _ _).mp ((hC _ _).mp (Classical.choose_spec he))

def phase (f : BooleanFunction n) (S : Finset I) (x : R) : ℂ := QGCT.Langlands.Arithmetic.walsh (f ∘ x) S

theorem phase_line (f : BooleanFunction n) {S : Finset I} {i : I} (hi : i ∈ S)
    (u : R) (x : BitString n) :
    phase f S (line i u x) = phaseSign (f x) * phase f (S.erase i) u := by
  unfold phase QGCT.Langlands.Arithmetic.walsh
  rw [← mul_prod_erase _ _ hi,Function.comp_apply,line_at]
  exact congrArg _ (prod_congr rfl fun t ht => by simp [line_off u x (mem_erase.mp ht).1])

theorem phase_const (f : BooleanFunction n) (S : Finset I) (u : R) :
    ∃ b, phase f S u = phaseSign b :=
  ⟨parityProbe id S (f ∘ u),(phaseSign_parityProbe id S (f ∘ u)).symm⟩

end Fiber

end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
