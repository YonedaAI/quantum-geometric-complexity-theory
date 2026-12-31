module

public import QGCT.TensorPricing.WebBound
public import QGCT.TensorPricing.Weighted

/-!
# Direct triangle as a three-site network

The conversion respects the specified three dimensions, even when
unequal. This provides exact feasible costs at every positive level.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open Real (log)

namespace QGCT.TensorPricing
open Triangle

namespace Web

def readThree {p s q : ℕ} :
    ((e : Fin 3) → Fin (![p,s,q] e)) ≃ (Fin p × Fin s × Fin q) :=
  Equiv.ofBijective (fun x => (x 0,x 1,x 2)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro x y h
      funext e
      fin_cases e
      · exact congrArg Prod.fst h
      · exact congrArg (fun a => a.2.1) h
      · exact congrArg (fun a => a.2.2) h
    · simp [Fintype.card_pi, Fin.prod_univ_three, mul_assoc])

variable {K P : Type*} [Field K] [PseudoMetricSpace P] {p s q r : ℕ}
  (hp : 0 < p) (hs : 0 < s) (hq : 0 < q)
  (A : Matrix (Fin r) (Fin p × Fin s) K) (B : Matrix (Fin r) (Fin p × Fin q) K)
  (C : Matrix (Fin r) (Fin s × Fin q) K)

def direct (hp : 0 < p) (hs : 0 < s) (hq : 0 < q)
    (A : Matrix (Fin r) (Fin p × Fin s) K) (B : Matrix (Fin r) (Fin p × Fin q) K)
    (C : Matrix (Fin r) (Fin s × Fin q) K) : Web (Fin 3) (Fin 3) K r where
  mark := id
  src := ![0,0,1]
  dst := ![1,2,2]
  dim := ![p,s,q]
  positive := by intro e; fin_cases e <;> simp [hp, hs, hq]
  node v x σ := ![A (x 0) (σ 0, σ 1), B (x 1) (σ 0, σ 2), C (x 2) (σ 1, σ 2)] v
  locality := by
    intro v x y σ τ hx he
    fin_cases v
    · change A _ _ = A _ _
      rw [hx 0 rfl, he 0 (by decide), he 1 (by decide)]
    · change B _ _ = B _ _
      rw [hx 1 rfl, he 0 (by decide), he 2 (by decide)]
    · change C _ _ = C _ _
      rw [hx 2 rfl, he 1 (by decide), he 2 (by decide)]

theorem direct_contract (i j k : Fin r) :
    (direct hp hs hq A B C).contract i j k =
      ∑ a, ∑ b, ∑ t, A i (a,b) * (B j (a,t) * C k (b,t)) := by
  let f : Fin p × Fin s × Fin q → K :=
    fun x => A i (x.1,x.2.1) * (B j (x.1,x.2.2) * C k (x.2.1,x.2.2))
  have he := readThree.sum_comp f
  simp only [Fintype.sum_prod_type] at he
  refine Eq.trans ?_ he
  refine sum_congr rfl fun σ _ => ?_
  rw [Fin.prod_univ_three,mul_assoc]
  rfl

theorem direct_diagonal (hex : Extracts A B C) : (direct hp hs hq A B C).Diagonal := by
  intro i j k
  have h := hex i j k
  rw [expansion] at h
  rw [direct_contract]
  exact h

omit [Field K] in
theorem direct_charge (T : Sites P) :
    (direct hp hs hq A B C).charge T.site =
      weighted (dist (T.site 0) (T.site 1)) (dist (T.site 0) (T.site 2))
        (dist (T.site 1) (T.site 2)) p s q := by
  rw [charge, Fin.sum_univ_three]
  rfl

end Web

namespace Sites

variable {K P : Type*} [Field K] [PseudoMetricSpace P] {p s q r : ℕ}
    (T : Sites P)

/-- The possible exact costs over finite graphs of arbitrary size. -/
def networkCosts (K : Type*) [Field K] (r : ℕ) : Set ℝ :=
  {z | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (W : Web V E K r) (y : V → P), W.Diagonal ∧ W.Placed T y ∧ W.charge y = z}

def price (K : Type*) [Field K] (r : ℕ) : ℝ := sInf (T.networkCosts K r)

theorem direct_cost (hr : 0 < r) (h : Supports K p s q r) :
    weighted (dist (T.site 0) (T.site 1)) (dist (T.site 0) (T.site 2))
      (dist (T.site 1) (T.site 2)) p s q ∈ T.networkCosts K r := by
  obtain ⟨hp,hs,hq⟩ := h.positive hr
  obtain ⟨A,B,C,he⟩ := h
  exact ⟨Fin 3,Fin 3,inferInstance,inferInstance,inferInstance,
    Web.direct hp hs hq A B C,T.site,Web.direct_diagonal hp hs hq A B C he,
    fun _ => rfl,Web.direct_charge hp hs hq A B C T⟩

theorem equal_bonds (hr : 0 < r) (h : Supports K q q q r) :
    2*T.half*log q ∈ T.networkCosts K r := by
  have he := T.direct_cost hr h
  convert he using 1
  rw [weighted,T.lengths 0 1 (by decide), T.lengths 0 2 (by decide),
    T.lengths 1 2 (by decide), half, Fin.sum_univ_three]
  ring

theorem feasible (K : Type*) [Field K] (hr : 0 < r) : (T.networkCosts K r).Nonempty :=
  ⟨_,T.direct_cost hr (supports_path K r)⟩

theorem cost_bdd (K : Type*) [Field K] (hr : 0 < r) : BddBelow (T.networkCosts K r) := by
  refine ⟨T.half*log r,?_⟩
  rintro _ ⟨V,E,hv,he,hd,W,y,h,hp,rfl⟩
  exact h.half_perimeter hr hp

theorem price_gap (K : Type*) [Field K] (hr : 0 < r) {u : ℝ} (hu : 0 ≤ u) (hg : T.Gap u) :
    T.half*log r + u/2*(minUnitCost K r - 3/2*log r) ≤ T.price K r := by
  apply le_csInf (T.feasible K hr)
  rintro _ ⟨V,E,hv,he,hd,W,y,h,hp,rfl⟩
  exact h.median_gap hr hp hu hg

theorem price_strict (K : Type*) [Field K] (hr : 2 ≤ r) {u : ℝ} (hu : 0 < u) (hg : T.Gap u) :
    T.half*log r < T.price K r :=
  lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (half_pos hu)
    (sub_pos.mpr (minUnitCost_strict K hr)))) (T.price_gap K (by omega) hu.le hg)

end Sites
end QGCT.TensorPricing
