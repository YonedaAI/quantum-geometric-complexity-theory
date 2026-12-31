module

public import QGCT.TensorPricing.GraphCost
public import Mathlib.Data.Nat.Log

/-!
# Exact two-site minima over arbitrary finite networks

For logarithmic edge weights the minimum is distance times log base two
of the matrix rank. For whole-bit edge widths the minimum instead uses
the ceiling of this logarithm. The same rounded minimum results when
one restricts dimensions to powers of two. All minima are attained on
one edge. Rank zero uses the project's convention of zero price and is
realized with a dimension-one edge.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset

namespace QGCT.TensorPricing

variable {V E K X Y P : Type*} [Field K] [PseudoMetricSpace P]

/-- Unused bond symbols can always be padded by zero coefficients. -/
theorem Carries.mono {M : Matrix X Y K} {d e : ℕ} (h : Carries M d) (hle : d ≤ e) :
    Carries M e := by
  obtain ⟨L,R,rfl⟩ := h
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hle
  let L' : Matrix X (Fin (d + b)) K :=
    Matrix.of fun x i => Fin.addCases (motive := fun _ => K) (L x) (fun _ => 0) i
  let R' : Matrix (Fin (d + b)) Y K :=
    Matrix.of fun i y => Fin.addCases (motive := fun _ => K) (fun j => R j y) (fun _ => 0) i
  refine ⟨L',R',?_⟩
  ext x y
  simp [Matrix.mul_apply, Fin.sum_univ_add, L', R']

namespace Network

/-- A two-vertex graph whose unique edge carries a specified factorization. -/
def bond {d : ℕ} (hd : 0 < d) (L : Matrix X (Fin d) K) (R : Matrix (Fin d) Y K) :
    Network Bool Unit X Y K where
  left := true
  right := false
  src _ := true
  dst _ := false
  dim _ := d
  positive _ := hd
  node
    | true, x, _, σ => L (x rfl) (σ () (Or.inl rfl))
    | false, _, y, σ => R (σ () (Or.inr rfl)) (y rfl)

@[simp] theorem contract_bond {d : ℕ} (hd : 0 < d) (L : Matrix X (Fin d) K)
    (R : Matrix (Fin d) Y K) : (bond hd L R).contract = L * R := by
  ext x y
  rw [contract, Matrix.of_apply, Matrix.mul_apply]
  simp only [Fintype.prod_bool]
  exact (Equiv.funUnique Unit (Fin d)).sum_comp (fun i => L x i * R i y)

omit [PseudoMetricSpace P] in
/-- Position the two vertices at the specified endpoints. -/
def endpoints (a b : P) : Bool → P := fun i => if i then a else b

omit [Field K] in
@[simp] theorem cost_bond (a b : P) {d : ℕ} (hd : 0 < d) (L : Matrix X (Fin d) K)
    (R : Matrix (Fin d) Y K) :
    (bond hd L R).cost (endpoints a b) = dist a b * bits d := by
  simp [cost, weightedLength, bond, endpoints]

/-- Every edge has an alphabet representable by an exact number of bits. -/
def Binary (G : Network V E X Y K) : Prop := ∀ e, ∃ b : ℕ, G.dim e = 2 ^ b

variable [Fintype E]

/-- Charge a whole number of bits on every edge, rounding locally. -/
def wholeCost (G : Network V E X Y K) (p : V → P) : ℝ :=
  G.weightedLength p (fun e => Nat.clog 2 (G.dim e))

omit [Field K] in
@[simp] theorem wholeCost_bond (a b : P) {d : ℕ} (hd : 0 < d) (L : Matrix X (Fin d) K)
    (R : Matrix (Fin d) Y K) :
    (bond hd L R).wholeCost (endpoints a b) = dist a b * Nat.clog 2 d := by
  simp [wholeCost, weightedLength, bond, endpoints]

omit [Field K] in
theorem Binary.wholeCost_eq_cost {G : Network V E X Y K} (h : G.Binary) (p : V → P) :
    G.wholeCost p = G.cost p := by
  unfold wholeCost cost weightedLength
  refine sum_congr rfl fun e _ => ?_
  obtain ⟨b,hb⟩ := h e
  dsimp only
  rw [hb, Nat.clog_pow _ _ (by decide), bits_pow, bits_two, mul_one]

variable [Fintype V] [DecidableEq E] [Finite Y] (G : Network V E X Y K)

/-- All binary encodings of individual crossing alphabets must jointly
accommodate the rank. -/
theorem clog_rank_le_cut (s : V → Bool) (hl : s G.left = true) (hr : s G.right ≠ true) :
    Nat.clog 2 G.contract.rank ≤ ∑ e with G.Cross s e, Nat.clog 2 (G.dim e) := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), ← prod_pow_eq_pow_sum]
  exact (G.rank_le_cut s hl hr).trans
    (prod_le_prod (fun e _ => Nat.le_pow_clog (by decide : 1 < 2) (G.dim e)))

theorem wholeCost_lower (p : V → P) :
    dist (p G.left) (p G.right) * Nat.clog 2 G.contract.rank ≤ G.wholeCost p := by
  refine G.cutBound_le_weightedLength p _ (fun _ => Nat.cast_nonneg _) _ ?_
  intro s hl hr
  unfold capacity
  simpa only [Nat.cast_sum] using
    (Nat.cast_le (α := ℝ)).mpr (G.clog_rank_le_cut s hl hr)

end Network

/-- Charges for all finite networks realizing a fixed matrix between two
specified sites. The universe of graph indices is fixed for this set.
The underlying inequalities `Network.price_le_cost` and
`Network.wholeCost_lower` hold in arbitrary universes. -/
def networkPrices (a b : P) (M : Matrix X Y K) : Set ℝ :=
  {q | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Network V E X Y K) (p : V → P), p G.left = a ∧ p G.right = b ∧
        G.contract = M ∧ q = G.cost p}

def wholeNetworkPrices (a b : P) (M : Matrix X Y K) : Set ℝ :=
  {q | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Network V E X Y K) (p : V → P), p G.left = a ∧ p G.right = b ∧
        G.contract = M ∧ q = G.wholeCost p}

def binaryNetworkPrices (a b : P) (M : Matrix X Y K) : Set ℝ :=
  {q | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
      (G : Network V E X Y K) (p : V → P), p G.left = a ∧ p G.right = b ∧
        G.contract = M ∧ G.Binary ∧ q = G.cost p}

variable [Fintype X] [Fintype Y]

open Network

/-- No graph of auxiliary tensors can beat one optimal bond. -/
theorem optimal_networkPrice (a b : P) (M : Matrix X Y K) :
    IsLeast (networkPrices a b M) (twoSitePrice a b M) := by
  constructor
  · let d := max 1 M.rank
    have hd : 0 < d := Nat.zero_lt_one.trans_le (le_max_left _ _)
    have he : bits d = bits M.rank := by
      rcases Nat.eq_zero_or_pos M.rank with hz | hp
      · simp [d, hz, bits]
      · rw [show d = M.rank from max_eq_right hp]
    obtain ⟨L,R,hm⟩ := (carries_rank M).mono (le_max_right 1 M.rank)
    refine ⟨Bool, Unit, inferInstance, inferInstance, inferInstance,
      bond hd L R, endpoints a b, rfl, rfl, ?_, ?_⟩
    · exact (contract_bond hd L R).trans hm.symm
    · rw [cost_bond, he, twoSitePrice]
  · rintro _ ⟨V, E, hV, hE, hdec, G, p, rfl, rfl, rfl, rfl⟩
    exact G.price_le_cost p

omit [Fintype X] [Fintype Y] in
theorem binaryNetworkPrices_subset_whole (a b : P) (M : Matrix X Y K) :
    binaryNetworkPrices a b M ⊆ wholeNetworkPrices a b M := by
  rintro _ ⟨V,E,hV,hE,hdec,G,p,hl,hr,hm,hb,rfl⟩
  exact ⟨V,E,hV,hE,hdec,G,p,hl,hr,hm,(hb.wholeCost_eq_cost p).symm⟩

/-- The rounded optimum is achieved with a single power-of-two alphabet. -/
theorem binary_optimum_mem (a b : P) (M : Matrix X Y K) :
    dist a b * Nat.clog 2 M.rank ∈ binaryNetworkPrices a b M := by
  have hd : 0 < 2 ^ Nat.clog 2 M.rank := by positivity
  obtain ⟨L,R,hm⟩ := (carries_rank M).mono (Nat.le_pow_clog (by decide : 1 < 2) _)
  refine ⟨Bool, Unit, inferInstance, inferInstance, inferInstance, bond hd L R,
    endpoints a b, rfl, rfl, ?_, fun _ => ⟨Nat.clog 2 M.rank, rfl⟩, ?_⟩
  · exact (contract_bond hd L R).trans hm.symm
  · rw [cost_bond, bits_pow, bits_two, mul_one]

/-- Local rounding gives the ceiling of the rank logarithm, once. -/
theorem optimal_wholeNetworkPrice (a b : P) (M : Matrix X Y K) :
    IsLeast (wholeNetworkPrices a b M) (dist a b * Nat.clog 2 M.rank) := by
  refine ⟨binaryNetworkPrices_subset_whole a b M (binary_optimum_mem a b M), ?_⟩
  rintro _ ⟨V, E, hV, hE, hdec, G, p, rfl, rfl, rfl, rfl⟩
  exact G.wholeCost_lower p

theorem optimal_binaryNetworkPrice (a b : P) (M : Matrix X Y K) :
    IsLeast (binaryNetworkPrices a b M) (dist a b * Nat.clog 2 M.rank) :=
  ⟨binary_optimum_mem a b M, fun _ h =>
    (optimal_wholeNetworkPrice a b M).2 (binaryNetworkPrices_subset_whole a b M h)⟩

end QGCT.TensorPricing
