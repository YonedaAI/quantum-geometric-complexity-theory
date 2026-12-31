module

public import QGCT.Masking.FieldCircuit
public import Mathlib.FieldTheory.PrimitiveElement

/-!
# Shared quadratic-size field multiplication

A power basis makes the product of two basis vectors depend only on
the sum of their exponents. The convolution circuit computes the bit
for each exponent once, then shares those bits across all coordinates
of the reduced field element.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits FiniteField
open Cslib.Circuits.Boolean (interpretation)

variable {n m : ℕ} {K : Type*} [Field K] [Algebra (ZMod 2) K]

/-- A binary basis given by consecutive powers of one element. -/
def IsPower (b : BinaryBasis m K) : Prop :=
  ∃ t : K, ∀ i : Fin m, b i = t ^ i.val

theorem exists_power_word (m : ℕ) [NeZero m] :
    ∃ b : BinaryBasis m (WordField m), IsPower b := by
  let p := Field.powerBasisOfFiniteOfSeparable (ZMod 2) (WordField m)
  have he : p.dim = m := by
    rw [← p.finrank]
    simpa using finrank_zmod_extension (ZMod 2) 2 m
  refine ⟨p.basis.reindex (finCongr he), p.gen, fun i => ?_⟩
  rw [Module.Basis.reindex_apply, p.basis_eq_pow]
  rfl

def exponentPair (p : Fin m × Fin m) : Fin (2*m) := ⟨p.1.val+p.2.val,by omega⟩

variable (b : BinaryBasis m K)

def convolution (x y : K) (j : Fin (2*m)) : ZMod 2 :=
  ∑ p : Fin m × Fin m with exponentPair p = j, b.repr x p.1 * b.repr y p.2

theorem repr_convolution {t : K} (ht : ∀ i : Fin m, b i = t ^ i.val)
    (x y : K) (r : Fin m) :
    b.repr (x * y) r = ∑ j : Fin (2*m), convolution b x y j * b.repr (t ^ j.val) r := by
  rw [repr_product, ← sum_fiberwise _ exponentPair]
  apply sum_congr rfl
  intro j _
  rw [convolution,sum_mul]
  apply sum_congr rfl
  intro p hp
  have he := congrArg Fin.val (mem_filter.mp hp).2
  rw [ht,ht, ← pow_add, show p.1.val + p.2.val = j.val from he]

variable {s : Set (BooleanFunction n)} {u v : BitString n → K}

def convolutionWires (u v : BitString n → K) : Set (BooleanFunction n) :=
  Set.range fun j x => bit.symm (convolution b (u x) (v x) j)

theorem synthesis_convolution (hu : wires b u ⊆ s) (hv : wires b v ⊆ s) :
    Synthesis interpretation s (convolutionWires b u v) (m*m*5+2*m) := by
  let S (j : Fin (2*m)) := univ.filter (fun p : Fin m × Fin m => exponentPair p = j)
  let F (p : Fin m × Fin m) (x : BitString n) := b.repr (u x) p.1 * b.repr (v x) p.2
  have hc (p : Fin m × Fin m) :
      Synthesis interpretation s {fun x => bit.symm (F p x)} 1 := by
    simp only [F,bit_mul]
    exact (synthesis_coord b hu p.1).and (synthesis_coord b hv p.2)
  have ht := Synthesis.family (fun j x => bit.symm (convolution b (u x) (v x) j))
    (fun j => (S j).card * 5 + 1) (fun j => synthesis_bit_sum (S j) F hc)
  have hs : ∑ j, (S j).card = m*m := by
    simp [S,sum_card_fiberwise_eq_card_filter]
  rwa [sum_add_distrib, ← sum_mul,hs,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at ht

theorem synthesis_reduce {t : K} (ht : ∀ i : Fin m, b i = t ^ i.val)
    (hc : convolutionWires b u v ⊆ s) :
    Synthesis interpretation s (wires b (fun x => u x * v x)) (m*(2*m*5+1)) := by
  have hr (r : Fin m) :
      Synthesis interpretation s {fun x => coord b r (u x * v x)} (2*m*5+1) := by
    let F (j : Fin (2*m)) (x : BitString n) :=
      convolution b (u x) (v x) j * b.repr (t ^ j.val) r
    have hf (j : Fin (2*m)) :
        Synthesis interpretation s {fun x => bit.symm (F j x)} 1 := by
      simp only [F,bit_mul]
      cases he : bit.symm (b.repr (t ^ j.val) r)
      · simpa using Synthesis.const (s := s) false
      simp only [Bool.and_true]
      exact (Synthesis.of_mem (hc ⟨j,rfl⟩)).mono .rfl .rfl (by decide)
    have hx := synthesis_bit_sum univ F hf
    simp only [card_univ,Fintype.card_fin] at hx
    simp only [coord,repr_convolution b ht]
    exact hx
  simpa only [wires,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    Synthesis.family (fun r x => coord b r (u x * v x)) (fun _ => 2*m*5+1) hr

/-- A uniform gate count for one multiplication in a power basis. -/
def productCost (m : ℕ) := 15*m^2+3*m

theorem synthesis_product (hb : IsPower b) (hu : wires b u ⊆ s) (hv : wires b v ⊆ s) :
    Synthesis interpretation s (wires b (fun x => u x * v x)) (productCost m) := by
  obtain ⟨t,ht⟩ := hb
  rw [show productCost m = m*m*5+2*m + m*(2*m*5+1) by unfold productCost; ring]
  exact (synthesis_convolution b hu hv).trans (synthesis_reduce b ht Set.subset_union_right)

theorem synthesis_add (hu : wires b u ⊆ s) (hv : wires b v ⊆ s) :
    Synthesis interpretation s (wires b (fun x => u x + v x)) (4*m) := by
  have hh (r : Fin m) :
      Synthesis interpretation s {fun x => coord b r (u x + v x)} 4 := by
    simp only [coord_add]
    exact (synthesis_coord b hu r).xor (synthesis_coord b hv r)
  simpa only [wires,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm m 4] using
    Synthesis.family (fun r x => coord b r (u x + v x)) (fun _ => 4) hh

end QGCT.Masking
