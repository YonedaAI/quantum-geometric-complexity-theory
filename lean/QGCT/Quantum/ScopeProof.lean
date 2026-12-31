module

public import QGCT.Quantum.ScopeRouting

/-!
# A gate lower bound from the local estimate

All reuse, discarded gates and exceptional labels are charged to
the same circuit. The two discarded-gate estimates are both needed.
The final term counts collisions between single-owner labels.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean QGCT.Quantum.Components

namespace QGCT.Quantum.Scope.Masking.Anchors

variable {n k : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
    {M : Masking C A} (Z : M.Anchors k)

variable {η : ℕ} {f : BooleanFunction n}

theorem count (hk : 2 ≤ k) (hn : C.NoDeadGates)
    (hc : C.Computes interpretation (single f)) (hf : Resilient f A (scale k))
    (hl : RoutedBound Z.roots Z.tree M.S Z.low η) :
    14*A.card ≤ 6*C.size + 11*Z.Z.card + 5*Z.extra.card + 6*Z.high.card + 4*η := by
  have he := local_estimate Z.roots Z.tree Z.low_disjoint Z.mask_bill (Z.survives hk hc hf) hl
  have hu := Z.input_bill
  have hb := Z.boundary_bill
  have hr := Z.roots_card
  have hd := Z.discarded_budget hn
  have hg := Z.gate_budget (Z.retain_mask hc (hf.mono (scale_le k)))
  have hx := card_sdiff_add_card_eq_card M.sub
  have hy : Z.high.card + Z.low.card = (A \ M.S).card :=
    card_sdiff_add_card_eq_card (show Z.low ⊆ A \ M.S from filter_subset _ _)
  omega

theorem scaled_count (hk : 2 ≤ k) (hn : C.NoDeadGates)
    (hc : C.Computes interpretation (single f)) (hf : Resilient f A (scale k))
    (hl : RoutedBound Z.roots Z.tree M.S Z.low η) :
    14*k*A.card ≤ (6*k+60)*C.size + 11*k + 4*k*η := by
  linarith only [Nat.mul_le_mul_left k (Z.count hk hn hc hf hl),
    Z.high_cost,Z.extra_cost,Z.cost]

open QGCT.BooleanSemantics (directedHamiltonian)

def loss (k m : ℕ) := 8*(4*(scale k+1)*m) + (4*k+2)

theorem routing_bound {m : ℕ} {G : Circuit signature (m*m) 1}
    {B : Masking G (arcInputs m)} (Y : B.Anchors k)
    (hk : 2 ≤ k) (hm : 12*scale k+24 ≤ m)
    (hc : G.Computes interpretation (single (directedHamiltonian m))) :
    RoutedBound Y.roots Y.tree B.S Y.low (loss k m) := by
  have hret := Y.retain_mask hc (hamiltonian_resilient (by have := scale_le k; omega))
  intro H hH z
  refine ⟨Y.route H z,Y.routed,?_⟩
  exact readout_bound (Y.local_readout hret hc H z)
    (fun _ hi => Y.active_sub hH (mem_filter.mp hi).1) hm
    (fun _ hi => Y.context_card hk (Y.active_degree hk hH (mem_filter.mp hi).1))
    (fun _ hi => Y.route_ties hi)

end QGCT.Quantum.Scope.Masking.Anchors
