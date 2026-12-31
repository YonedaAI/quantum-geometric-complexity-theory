module

public import QGCT.Masking.QuerySparseCompress
public import QGCT.Masking.QueryRidgeRealization

/-!
# Weighted phase lists in the reversible query model

The same signed permutations prepare any choice of normalized branch
weights. We retain a support bound even when some of the weights vanish.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open scoped Classical

namespace Coherent.Sparsify

open Fingerprint
open Coherent.Dense (Support)
open Coherent.Dense.Ridge (gatesFor gates_sparse)
open Coherent.Dense.Quadratic (Sparse)

variable {n k q : ℕ} {J : Type} [Fintype J] {p : J → ℝ}

def start (p : J → ℝ) (s : J → Plan n) : Space n (Bool × J) :=
  pack fun j => (p j:ℂ) • Coherent.initial (s j)

def finish (p : J → ℝ) (S : J → Finset (BitString n)) (f : BooleanFunction n) :
    Space n (Bool × J) := pack fun j => (p j:ℂ) • character f (S j) • rest n

theorem support (p : J → ℝ) (s : J → Plan n) (hq : Fintype.card J ≤ 2^q) :
    Support (start p s) (q+2) := by
  let W (z : (Bool × J) × Bool) := ((addr (s z.1.2 0) z.1.1,z.1),z.2)
  have he : univ.filter (fun i => start p s i ≠ 0) ⊆ univ.image W := by
    rintro ⟨⟨x,b,j⟩,a⟩ hi
    have hh := (mem_filter.mp hi).2
    have hx : x = addr (s j 0) b := by
      by_contra h
      simp [start,pack,Coherent.initial,packet_apply,h] at hh
    exact mem_image.mpr ⟨((b,j),a),mem_univ _,by simp only [W,hx]⟩
  apply ((card_le_card he).trans card_image_le).trans
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,pow_add]
  linarith

theorem unit (hp : ∑ j, p j^2 = 1) (s : J → Plan n) : ‖start p s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [start,pack_norm,norm_smul,Coherent.initial,packet_unit,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,hp,one_pow]

theorem batch (p : J → ℝ) (s : J → Plan n) (f : BooleanFunction n) (t : ℕ) :
    queryRun (start p s) (gatesFor s) (bitOracle (Bool × J) f) t =
      pack fun j => (p j:ℂ) • queryRun (Coherent.initial (s j)) (gates (s j))
        (bitOracle Bool f) t := by
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [queryRun,ih,bit_pack,gatesFor,parallel_pack]
    exact congrArg pack (funext fun j => by simp only [queryRun,map_smul])

theorem realizes (S : J → Finset (BitString n)) (ht : ∀ j, #(S j) ≤ k)
    (hp : ∑ j, p j^2 = 1) (hq : Fintype.card J ≤ 2^q)
    {A : Module.End ℂ (Space n (Bool × J))} (hs : A.IsSymmetric) (ha : IsEffect A) :
    ∃ E : Experiment n k, Sparse E (q+2) (fun _ => 0) ∧
      ∀ f, E.accept f = prob A (finish p S f) := by
  choose s hh using fun j => phase_plan (S j) (ht j)
  let E : Experiment n k := ⟨Bool × J,start p s,unit hp s,gatesFor s,A,hs,ha⟩
  refine ⟨E,⟨support p s hq,fun r _ i => gates_sparse s r i⟩,fun f => ?_⟩
  change prob A (queryRun (start p s) (gatesFor s) (bitOracle _ f) k) = _
  rw [batch]
  simp only [hh,finish]

end Coherent.Sparsify

end QGCT.Masking
