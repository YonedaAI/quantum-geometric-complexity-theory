module

public import QGCT.Masking.QueryRidgeEffect

/-!
# Sparse implementation of a superposition of marked characters

A uniform list of M characters uses at most 4M nonzero initial
entries and one nonzero per gate column. The binary effect is
arbitrary and may depend on the entire list.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Quantum
open Cslib.Quantum (ket norm_ket)
open scoped Classical

namespace Coherent.Dense.Ridge

open Fingerprint
open Quadratic (Sparse)

variable {J : Type} [Fintype J] {n k q : ℕ}

def start (s : J → Plan n) : Space n (Bool × J) :=
  pack fun j => (normal J:ℂ) • initial (s j)

def gatesFor (s : J → Plan n) : Gates n (Bool × J) :=
  fun i => parallel fun j => gates (s j) i

theorem support (s : J → Plan n) (hq : Fintype.card J ≤ 2^q) : Support (start s) (q+2) := by
  let W (z : (Bool × J) × Bool) := ((addr (s z.1.2 0) z.1.1,z.1),z.2)
  have he : univ.filter (fun i => start s i ≠ 0) ⊆ univ.image W := by
    rintro ⟨⟨x,b,j⟩,a⟩ hi
    have hh := (mem_filter.mp hi).2
    have hx : x = addr (s j 0) b := by
      by_contra h
      simp [start,pack,initial,packet_apply,h] at hh
    exact mem_image.mpr ⟨((b,j),a),mem_univ _,by simp only [W,hx]⟩
  apply ((card_le_card he).trans card_image_le).trans
  rw [card_univ,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,pow_add]
  linarith

theorem unit [Nonempty J] (s : J → Plan n) : ‖start s‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp only [start,pack_norm,norm_smul,initial,packet_unit,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,sum_const,card_univ,nsmul_eq_mul,normal_sq,one_pow]

theorem mass (x : J → Space n Bool) :
    ∑ i, ‖pack x i‖ = ∑ j, ∑ i, ‖x j i‖ := by
  simp only [pack,WithLp.ofLp_toLp,Fintype.sum_prod_type_right]
  rw [sum_comm]

theorem same_mass (s : J → Plan n) (r : ℕ) (x : Space n (Bool × J)) :
    ∑ i, ‖gatesFor s r x i‖ = ∑ i, ‖x i‖ := by
  have hl : ∑ i, ‖x i‖ = ∑ j, ∑ i, ‖fiber x j i‖ := by
    simpa only [pack_fiber] using mass (fiber x)
  rw [hl]
  change ∑ i, ‖(pack fun j => gates (s j) r (fiber x j)) i‖ = _
  rw [mass]
  exact sum_congr rfl fun j _ => by
    rw [gates,LinearIsometryEquiv.trans_apply,Cycles.carrier_mass,Cycles.carrier_mass]

theorem gates_sparse (s : J → Plan n) (r : ℕ) (i : (BitString n × (Bool × J)) × Bool) :
    Support (gatesFor s r (EuclideanSpace.basisFun _ ℂ i)) 0 := by
  let x := EuclideanSpace.basisFun _ ℂ i
  have hl : ∑ j, ‖gatesFor s r x j‖ ≤ 1 := by
    rw [same_mass]
    simp [x,EuclideanSpace.basisFun_apply,apply_ite Norm.norm]
  obtain ⟨j,z,_,he⟩ := ClassicalPath.single ((gatesFor s r).norm_map x |>.trans
    ((EuclideanSpace.basisFun _ ℂ).norm_eq_one i)) hl
  change Support (gatesFor s r x) 0
  rw [he,Support,pow_zero]
  apply le_trans (b := #({j} : Finset _)) _ (card_singleton _).le
  apply card_le_card
  intro a ha
  by_contra hh
  have h := (mem_filter.mp ha).2
  simp [ket,show a ≠ j by simpa using hh] at h

theorem realizes [Nonempty J] (S : J → Finset (BitString n)) (ht : ∀ j, #(S j) ≤ k)
    (hq : Fintype.card J ≤ 2^q) {A : Module.End ℂ (Space n (Bool × J))}
    (hs : A.IsSymmetric) (ha : IsEffect A) :
    ∃ E : Experiment n k, Sparse E (q+2) (fun _ => 0) ∧
      ∀ f, E.accept f = prob A (state S f) := by
  choose s hh using fun j => phase_plan (S j) (ht j)
  let E : Experiment n k := ⟨Bool × J,start s,unit s,gatesFor s,A,hs,ha⟩
  refine ⟨E,⟨support s hq,fun r _ i => gates_sparse s r i⟩,fun f => ?_⟩
  change prob A (queryRun (start s) (gatesFor s) (bitOracle _ f) k) = _
  unfold start gatesFor
  rw [batch]
  simp only [hh,state]

end Coherent.Dense.Ridge

end QGCT.Masking
