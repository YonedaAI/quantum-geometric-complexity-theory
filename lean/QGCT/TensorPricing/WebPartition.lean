module

public import QGCT.TensorPricing.Web

/-!
# Every three-cell partition yields a dimension bound

An exact contraction remains exact when we sum the interior coordinates
within each cell first. This is a finite change of order in the tensor
contraction. It does not assume positive coefficients or injective nodes.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset
open Real (log)
namespace QGCT.TensorPricing

namespace Triangle

theorem Extracts.to_supports {P S Q K : Type*} [Field K]
    [Fintype P] [Fintype S] [Fintype Q] {r : ℕ}
    {A : Matrix (Fin r) (P × S) K} {B : Matrix (Fin r) (P × Q) K}
    {C : Matrix (Fin r) (S × Q) K} (h : Extracts A B C) :
    Supports K (Fintype.card P) (Fintype.card S) (Fintype.card Q) r := by
  let f := (Fintype.equivFin P).symm
  let g := (Fintype.equivFin S).symm
  let u := (Fintype.equivFin Q).symm
  refine ⟨Matrix.of fun i x => A i (f x.1,g x.2),
    Matrix.of fun i x => B i (f x.1,u x.2),
    Matrix.of fun i x => C i (g x.1,u x.2),?_⟩
  intro i j k
  rw [expansion, ← h, expansion]
  simp only [Matrix.of_apply]
  rw [← f.sum_comp]
  refine sum_congr rfl fun p _ => ?_
  rw [← g.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  exact u.sum_comp fun t => A i (f p,g s) * (B j (f p,t)*C k (g s,t))

end Triangle

namespace Web

open Channel Triangle
variable {V E K : Type*} {r : ℕ} (W : Web V E K r) (c : V → Fin 3)
variable [Fintype E] [DecidableEq E]

def volume (t : Channel) : ℕ := Fintype.card (W.Packet c t)

theorem volume_eq (t : Channel) :
    W.volume c t = ∏ e with W.channel c e = t, W.dim e := by
  rw [prod_subtype _ (p := fun e => W.channel c e = t) (F := inferInstance) (by simp) W.dim]
  simp [volume, Packet, Fintype.card_pi]

theorem log_volume (t : Channel) :
    log (W.volume c t) = ∑ e, if W.channel c e = t then log (W.dim e) else 0 := by
  rw [W.volume_eq, Nat.cast_prod, Real.log_prod, sum_filter]
  intro e _
  exact (Nat.cast_pos.mpr (W.positive e)).ne'

variable [Fintype V] [Field K]

theorem contract_by_cell (hc : W.Separates c) (i j k : Fin r) :
    W.contract i j k =
      ∑ p, ∑ s, ∑ q, (∑ x, W.sideA c i p s x) *
        ((∑ y, W.sideB c j p q y) * (∑ z, W.sideC c k s q z)) := by
  rw [contract, ← (W.split c).symm.sum_comp (fun σ => ∏ v, W.node v ![i,j,k] σ)]
  simp only [Tuple, Fintype.sum_prod_type, W.product_by_cell c hc,
    sum_mul_sum]
  simp only [Finset.mul_sum]

variable {W c}

theorem Diagonal.collapse (h : W.Diagonal) (hc : W.Separates c) :
    Supports K (W.volume c ab) (W.volume c ac) (W.volume c bc) r := by
  let A := Matrix.of fun (i : Fin r) (a : W.Packet c ab × W.Packet c ac) =>
    ∑ x, W.sideA c i a.1 a.2 x
  let B := Matrix.of fun (j : Fin r) (b : W.Packet c ab × W.Packet c bc) =>
    ∑ y, W.sideB c j b.1 b.2 y
  let C := Matrix.of fun (k : Fin r) (b : W.Packet c ac × W.Packet c bc) =>
    ∑ z, W.sideC c k b.1 b.2 z
  have he : Extracts A B C := by
    intro i j k
    rw [expansion]
    exact (W.contract_by_cell c hc i j k).symm.trans (h i j k)
  exact he.to_supports

/-- The cost of crossing a partition, charging every edge once. -/
def crossing (W : Web V E K r) (c : V → Fin 3) : ℝ :=
  ∑ e, (if c (W.src e) ≠ c (W.dst e) then 1 else 0) * log (W.dim e)

omit [Fintype V] [Field K] in
theorem crossing_eq (W : Web V E K r) (c : V → Fin 3) :
    W.crossing c = unitCost (W.volume c ab) (W.volume c ac) (W.volume c bc) := by
  simp only [crossing, unitCost, W.log_volume, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  unfold channel
  generalize c (W.src e) = i
  generalize c (W.dst e) = j
  fin_cases i <;> fin_cases j <;> simp [tag]

theorem Diagonal.multiway (h : W.Diagonal) (hr : 0 < r) (hc : W.Separates c) :
    minUnitCost K r ≤ W.crossing c := by
  rw [crossing_eq]
  exact (minUnitCost_isLeast K hr).2 ⟨_,_,_,h.collapse hc,rfl⟩

end Web
end QGCT.TensorPricing
