module

public import QGCT.Moments.Circuits
public import Cslib.Computability.Circuit.Boolean.Synthesis

/-!
# Shared circuit synthesis of sparse truth tables

For a batch of d accepted addresses, group the input wires by their
d-bit pattern. One conjunction for each pattern and each sign tests
all coordinates in the group. All d minterms can then share these
conjunctions, costing O(n) gates when d is half the logarithm of n.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits Cslib.Circuits.Boolean QGCT.Moments
open scoped Classical

namespace Coherent.Sparse

variable {n m d : ℕ} {S : Finset (BitString n)} {f : BooleanFunction n}

def checks (P : Fin n → BitString d) (j : BitString d × Bool) : BooleanFunction n :=
  fun x => decide (∀ i ∈ univ.filter (fun i => P i = j.1), x i = j.2)

theorem checks_cost (P : Fin n → BitString d) :
    Synthesis interpretation (inputs n) (Set.range (checks P)) (4*n + 2*2^d) := by
  let T (y : BitString d) := univ.filter fun i => P i = y
  have hl (b : Bool) (i : Fin n) : Synthesis interpretation (inputs n)
      {fun x => decide (x i = b)} 1 := by
    have hi : Synthesis interpretation (inputs n) {fun x => x i} 0 := Synthesis.of_mem ⟨i,rfl⟩
    cases b
    · simpa using hi.not
    simpa using hi.mono .rfl .rfl (by decide : 0 ≤ 1)
  have hh (j : BitString d × Bool) : Synthesis interpretation (inputs n)
      {checks P j} (#(T j.1)*2 + 1) := by
    unfold checks
    simpa [T] using Synthesis.forall_mem (T j.1)
      (fun i x => decide (x i = j.2)) (fun _ => 1) (fun i _ => hl j.2 i)
  apply (Synthesis.family _ _ hh).mono .rfl .rfl
  have ht : ∑ y, #(T y) = n := by
    simpa [T] using sum_card_fiberwise_eq_card_filter univ univ P
  rw [Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_bool,smul_eq_mul,← mul_sum,sum_add_distrib,
    ← sum_mul,ht,BitString,Fintype.card_fun,Fintype.card_fin]
  exact le_of_eq (by ring)

def target (y : BitString n) : BooleanFunction n := fun x => decide (x = y)

theorem minterms (Y : Fin d → BitString n) :
    Synthesis interpretation (inputs n) (Set.range (target ∘ Y))
      (4*n + 2*2^d + d*(2^d+1)) := by
  let P (i : Fin n) : BitString d := fun j => Y j i
  let R := inputs n ∪ Set.range (checks P)
  have hh (j : Fin d) : Synthesis interpretation R {target (Y j)} (2^d+1) := by
    have he : target (Y j) = fun x => decide
        (∀ y ∈ (univ : Finset (BitString d)), checks P (y,y j) x = true) := by
      funext x
      simp only [target,checks,decide_eq_true_eq,decide_eq_decide,mem_univ,true_implies,
        mem_filter,true_and]
      constructor
      · rintro rfl y i rfl
        rfl
      intro h
      exact funext fun i => h (P i) i rfl
    rw [he]
    simpa [BitString] using Synthesis.forall_mem univ
      (fun y : BitString d => checks P (y,y j)) (fun _ => 0)
      (fun y _ => Synthesis.of_mem (s := R) (Or.inr ⟨(y,y j),rfl⟩))
  apply (checks_cost P).trans
  simpa using Synthesis.family (target ∘ Y) (fun _ => 2^d+1) hh

theorem sparse (hS : #S ≤ m*d) (hf : ∀ x ∉ S, f x = false) :
    size f ≤ m*(4*n+2*2^d+d*(2^d+1)) + #S + 1 := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card (Fin m × Fin d) by simpa)
  let Z := Function.extend e Subtype.val (fun _ => fun _ => false)
  let R i := Set.range (target ∘ fun j => Z (i,j))
  have hs : Synthesis interpretation (inputs n) (⋃ i, R i)
      (m*(4*n+2*2^d+d*(2^d+1))) := by
    simpa using Synthesis.iUnion R (fun _ => 4*n+2*2^d+d*(2^d+1))
      (fun i => minterms (fun j => Z (i,j)))
  let A := S.filter fun y => f y
  have ht (i : BitString n) (hi : i ∈ A) :
      Synthesis interpretation (inputs n ∪ ⋃ j, R j) {target i} 0 := by
    let v : S := ⟨i,(mem_filter.mp hi).1⟩
    apply Synthesis.of_mem
    exact Or.inr (Set.mem_iUnion.mpr ⟨(e v).1,(e v).2,
      congrArg target (e.injective.extend_apply Subtype.val (fun _ => fun _ => false) v)⟩)
  have he : (fun x => decide (∃ i ∈ A, target i x = true)) = f := by
    funext x
    by_cases hx : x ∈ S
    · simp [target,A,hx]
    simp [target,A,hx,hf x hx]
  have hv := (hs.trans (Synthesis.exists_mem A target (fun _ => 0) ht)).complexity_le
  rw [he] at hv
  apply hv.trans
  simp only [sum_const,zero_add,smul_eq_mul,mul_one,add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_right (card_filter_le _ _) _) _

def width (n : ℕ) := Nat.log 2 n / 2

theorem width_bounds (hn : 16 ≤ n) :
    width n + 2 ≤ 2^width n ∧ 2*width n + 1 ≤ n ∧ 2^width n * 2^width n ≤ n := by
  have hlog : 4 ≤ Nat.log 2 n := (show 4 = Nat.log 2 16 by decide).trans_le
    (Nat.log_mono_right hn)
  have hu := Nat.log_lt_self 2 (by omega : n ≠ 0)
  have he (d : ℕ) (hd : 2 ≤ d) : d + 2 ≤ 2^d := by
    induction d,hd using Nat.le_induction with
    | base => decide
    | succ d hd ih => rw [pow_succ]; omega
  unfold width
  refine ⟨he _ (by omega),by omega,?_⟩
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega : _ ≤ Nat.log 2 n)).trans
    (Nat.pow_log_le_self _ (by omega))

theorem cost_log (hn : 16 ≤ n) (hm : 0 < m) (hS : #S ≤ m * width n)
    (hf : ∀ x ∉ S, f x = false) : size f ≤ m * (6*n) := by
  obtain ⟨h₁,h₂,h₃⟩ := width_bounds hn
  apply (sparse hS hf).trans
  have he : 4*n+2*2^width n+width n*(2^width n+1) + width n + 1 ≤ 6*n := by
    linarith only [h₂,(Nat.mul_le_mul_right (2^width n) h₁).trans h₃]
  have hu := Nat.mul_le_mul_left m he
  rw [mul_add,mul_add,mul_one] at hu
  omega

end Coherent.Sparse

end QGCT.Masking
