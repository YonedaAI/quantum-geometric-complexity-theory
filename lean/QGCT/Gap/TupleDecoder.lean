module

public import QGCT.Gap.TupleBlock

/-!
# Sharing the low address minterms across high addresses

The number of output labels can be arbitrarily large relative
to the input arity. The decoder budget is at most three gates
per label at every width.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


variable {r t : ℕ}

def priceTag (k r : ℕ) := k + 2^k*(k-1) + (2^r*(2*2^k-1) + fee r)

theorem blocks (hk : 0 < k) (r : ℕ) : Budget (k+r) (priceTag k r) := by
  intro n S a v ha hv
  let l (i : Fin k) := a (i.castAdd r)
  let u (i : Fin r) := a (Fin.natAdd k i)
  let q (y : BitString r) (w : BitString k) := v (Fin.append w y)
  let p y := decode l (q y)
  have hp : Synthesis interpretation (S ∪ low l) (Set.range p) (2^r*(2*2^k-1)) := by
    have h := Synthesis.family p (fun _ => 2*2^k-1) (fun y =>
      block_leaf l (q y) (S:=S ∪ low l) (fun _ => Or.inl (hv _)) Set.subset_union_right)
    simpa [rows] using h
  have he : decode u p = decode a v := by
    funext x
    have hu : Fin.append (fun i => l i x) (fun i => u i x) = (fun i => a i x) := by
      funext i
      cases i using Fin.addCases <;> simp [l,u]
    simp only [decode,p,q,hu]
  rw [← he]
  exact (block_library l (fun _ => ha _) hk).trans (hp.trans
    (tree u p (fun _ => Or.inl (Or.inl (ha _))) (fun y => Or.inr ⟨y,rfl⟩)))

theorem priceTag_bound (hk : 0 < k) (r : ℕ) :
    priceTag k r ≤ 2*2^(k+r) + 2*2^r + k*2^k + r := by
  have hu : 0 < 2^r := by positivity
  have ht : 0 < 2^k := by positivity
  have hm : k ≤ 2^k := (Nat.lt_two_pow_self (n:=k)).le
  rw [priceTag,fee,pow_add,Nat.mul_sub,Nat.mul_sub,mul_one,mul_one]
  have hh : 2^k ≤ 2^k * k := Nat.le_mul_of_pos_right _ hk
  have hh' : 2^r ≤ 2^r * (2*2^k) := Nat.le_mul_of_pos_right _ (by positivity)
  rw [show 2^r * (2*2^k) = 2*(2^k *2^r) by ring] at hh' ⊢
  rw [mul_comm (2^k) k] at hh ⊢
  omega

theorem uniform (d : ℕ) : Budget d (3*2^d) := by
  by_cases hd : d < 3
  · apply Budget.mono (plain d)
    interval_cases d <;> decide
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hd)
  rw [show 3+s = 2+(s+1) by omega]
  apply Budget.mono (blocks (by decide : 0 < 2) (s+1))
  have h : s+4 ≤ 2*2^(s+1) := by
    have := Nat.lt_two_pow_self (n:=s)
    rw [pow_succ]
    omega
  rw [priceTag,fee,pow_add 2 2 (s+1)]
  norm_num
  omega

end QGCT.Gap.Tuple
