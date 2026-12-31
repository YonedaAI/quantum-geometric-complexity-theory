module

public import QGCT.Gap.TupleSparsePool

/-!
# Polynomial distortion on sparse families

An nᵉ scalar bound valid on arities from n to 2n gives the
explicit 512·2ᵉ·n^(p+e+2) bound for every n-bit pool having
at most nᵖ true columns per row. This is simultaneous in all
batch sizes and requires no promise on the outputs apart
from their row weight.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Sparse

variable {v : Fin k → BooleanFunction n} {q R t : ℕ}
  {i j : Fin k} {x : BitString n}


open Filter

variable {p e : ℕ}

def rate (p e n : ℕ) := 512*2^e*n^(p+e+2)

theorem rate_bound (ht : t ≤ n^p) (hr : R ≤ 4*n) (hm : m ≤ 2*n) :
    32*t*R^2*m^e ≤ rate p e n := by
  apply (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ ht)
    (Nat.pow_le_pow_left hr 2)) (Nat.pow_le_pow_left hm e)).trans_eq
  rw [rate,mul_pow 2 n,pow_add n (p+e),pow_add n p]
  ring

theorem pull_all (hn : 0 < n) (hbig : 9*n^(p+1) ≤ 2^n) (ht : Thin S (n^p))
    (h : ∀ m, n ≤ m → m ≤ 2*n → ∀ f : BooleanFunction m, HasFactor {f} (m^e)) :
    HasFactor S (rate p e n) := by
  obtain ⟨k,v,hv⟩ := enumerate S
  rcases Nat.eq_zero_or_pos k with hk|hk
  · exact hv.free hk _
  let t := min (n^p) k
  have hp : 0 < t := lt_min (by positivity) hk
  have hu := hv.weight ht
  obtain ⟨hr,_,hm⟩ := short_bound hn hk hv.paid.1 hu (min_le_left _ _) hbig
  obtain ⟨f,hf⟩ := compile hu hp
  have hle : n+extra n k t ≤ 2*n := by unfold t; omega
  have hd := h _ (Nat.le_add_right _ _) hle f
  have hz : 1 ≤ (n+extra n k t)^e := by exact Nat.pow_pos (by omega)
  exact hv.factor ((hf.pull hv.paid hp (min_le_right _ _) hz hd).mono
    (rate_bound (min_le_left _ _) hr hle))

theorem power (h : PolynomialDistortion) (p : ℕ) :
    ∃ e, ∀ᶠ n in atTop, ∀ S : Pool n, Thin S (n^p) → HasFactor S (rate p e n) := by
  obtain ⟨e,n₀,hh⟩ := polynomial_iff_eventual.mp h
  refine ⟨e,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop n₀,
    Nat.eventually_mul_pow_le_pow 9 (p+1) (show 1 < 2 by decide)] with n hn hl hu
  exact fun S hS => pull_all hn hu hS (fun m hm _ => hh m (hl.trans hm))

def Uniform (W : ℕ → ℕ) :=
  ∃ D, PolynomiallyBounded D ∧ ∀ n, ∀ S : Pool n, Thin S (W n) → HasFactor S (D n)

theorem sparse_all (h : PolynomialDistortion) {W : ℕ → ℕ} (hw : PolynomiallyBounded W) :
    Uniform W := by
  obtain ⟨p,hp⟩ := hw
  obtain ⟨e,he⟩ := power h p
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hp.and he)
  let D := fun n => if m ≤ n then rate p e n else poolCost (Set.univ : Pool n)
  refine ⟨D,⟨p+e+2+1,?_⟩,?_⟩
  · filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (512*2^e:ℕ)] with n hn hu
    rw [show D n = rate p e n by simp [D,hn],rate,pow_succ n (p+e+2),Nat.mul_comm (n^_)]
    exact Nat.mul_le_mul_right _ hu
  intro n S hS
  unfold D
  split
  · next hmn =>
    obtain ⟨h₁,h₂⟩ := hm n hmn
    exact h₂ S (fun x => (hS x).trans h₁)
  exact finite_factor _

theorem uniform_iff {W : ℕ → ℕ} (hw : PolynomiallyBounded W) (hp : ∀ n, 1 ≤ W n) :
    PolynomialDistortion ↔ Uniform W := by
  refine ⟨fun h => sparse_all h hw,?_⟩
  rintro ⟨D,hD,h⟩
  refine ⟨D,hD,fun n f => h n {f} ?_⟩
  intro x
  have hi : {g ∈ ({f} : Pool n) | g x = true} ⊆ {f} := fun _ hg => hg.1
  exact (Set.ncard_mono hi).trans ((Set.ncard_singleton _).le.trans (hp n))

end Sparse

end QGCT.Gap.Tuple