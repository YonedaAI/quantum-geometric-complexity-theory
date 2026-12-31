module

public import QGCT.NameGrowth.Memory
public import QGCT.NameGrowth.Basis
public import QGCT.NameGrowth.Queries
public import QGCT.NameGrowth.Bulk

/-!
# Boundary dimension for parity measurements of SAT error supports

This is a one-way readout task. The sender knows a support and encodes
it before the query is chosen. The cost counts every classical branch.
It is independent of the time needed to compute any one query.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Real Finset
open Cslib Cslib.Circuits Cslib.Circuits.Boolean
open scoped Topology Classical ComplexOrder

namespace QGCT.NameGrowth

theorem basis_cost {I J : Type} [Fintype I] [Fintype J] (z : J → I → ℝ)
    (hz : ∀ j i, z j i = 1 ∨ z j i = -1)
    {b : ℝ} (hb : b ≤ 1) : Fintype.card I ∈ costs z b := by
  obtain ⟨ρ,P,hρ,hP,h⟩ := basis_reads z hz
  refine ⟨Unit,inferInstance,fun _ => (),fun _ => I,fun _ => inferInstance,
    fun _ => inferInstance,ρ,fun j _ => P j,hρ,fun j _ => hP j,?_,by simp⟩
  have he (j : J) (i : I) : z j i * (2 * (ρ i * P j).trace.re - 1) = 1 := by
    rw [h,←sq,sq_eq_one_iff]
    exact hz j i
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [mul_comm (Fintype.card J : ℝ)]
  gcongr
  exact mul_le_of_le_one_left (by positivity) hb

def price (F : Finset (Finset ℕ)) (b : ℝ) : ℕ := sInf (costs (paritySign F) b)

theorem price_spec (F : Finset (Finset ℕ)) {b : ℝ} (hb : b ≤ 1) :
    IsLeast (costs (paritySign F) b) (price F b) := by
  have hn := basis_cost (paritySign F) (parity_sign F) hb
  exact ⟨Nat.sInf_mem ⟨_,hn⟩,fun _ h => Nat.sInf_le h⟩

theorem price_bounds (F : Finset (Finset ℕ)) {b : ℝ} (hp : 0 ≤ b) (hb : b ≤ 1) :
    b^2 * F.card ≤ (price F b:ℝ) ∧ price F b ≤ F.card := by
  have h := price_spec F hb
  constructor
  · simpa only [Fintype.card_coe] using
      cost_lower (z:=paritySign F) (fun i j => by
        by_cases he : i = j <;> simpa [he] using parity_orthogonal F i j) hp h.1
  · simpa only [Fintype.card_coe] using h.2 (basis_cost _ (parity_sign F) hb)

theorem price_one (F : Finset (Finset ℕ)) : price F 1 = F.card := by
  obtain ⟨h₁,h₂⟩ := price_bounds F zero_le_one le_rfl
  exact le_antisymm h₂ (by simpa using h₁)

theorem price_sharp {c : ℕ} {F : ℕ → Finset (Finset ℕ)} (hf : Populated c F)
    {b : ℝ} (hp : 0 < b) (hb : b ≤ 1) : Sharp c (fun L => price (F L) b) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / b^2)
  have he : 1 ≤ (N:ℝ)*b^2 := ((div_lt_iff₀ (by positivity : 0 < b^2)).mp hN).le
  apply hf.2.polynomial (a:=1) (b:=1) hf.2.eventually_pos
  filter_upwards [eventually_ge_atTop N] with L hL
  obtain ⟨hl, hu⟩ := price_bounds (F L) hp.le hb
  rw [pow_one]
  refine ⟨?_,hu.trans (Nat.le_mul_of_pos_left _ (by omega))⟩
  have ht : (F L).card ≤ N * price (F L) b := by
    have hr : ((F L).card:ℝ) ≤ (N:ℝ) * (price (F L) b:ℝ) := by
      calc
        _ ≤ ((N:ℝ) * b^2) * (F L).card := le_mul_of_one_le_left (by positivity) he
        _ ≤ _ := by rw [mul_assoc]; gcongr
    exact_mod_cast hr
  exact ht.trans (Nat.mul_le_mul_right _ (by omega))

theorem error_price {σ : ℕ → Signature} (C : ∀ L : ℕ, Circuit (σ L) L 1)
    (B : ∀ L, Interpretation (σ L) Bool)
    (hh : ∀ᶠ L in atTop, (C L).FanInAtMost 2 ∧ (C L).size + 426 ≤ L)
    (cuts : Finset ℝ) (hx : ∀ x ∈ cuts, 0 ≤ x) {δ b : ℝ} (hd : 0 < δ)
    (hp : 0 < b) (hb : b ≤ 1) :
    Sharp 11 (fun L => price (nearAll 11 cuts δ L (mistakes C B L)) b) :=
  price_sharp (bulk_errors C B hh cuts hx hd) hp hb

end QGCT.NameGrowth
