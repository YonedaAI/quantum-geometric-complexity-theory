module

public import QGCT.Quantum.BranchSingleton
public import QGCT.Quantum.TowerRenew

/-!
# Recovering the chamber bound after a disjoint packing
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Tower

variable {m k K P d : ℕ} {C : Circuit signature (m*m) 1}
    {i : Fin (m*m)} {S T X : Finset (Fin (m*m))} {g h : Fin C.size}
    {B F : Finset (Fin m)}
    {π : BitString (m*m) → Prop}
    {Y U V : Finset (Fin C.size)}

open scoped Classical

variable {A : Finset (Fin (m*m))} {D G : Frame C A π}

theorem Stop.extract (a : D.Stop G P X Y)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (h : Projects π B d) (ha : G.active ⊆ eligible B)
    (hd : 2*(k*P)+2 ≤ d) :
    ∃ S T U V z, G.Cluster k P S T U V z ∧
      G.Regular k P (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)) := by
  have ht := swaps_on hc h a.bound ha hd
  obtain ⟨S,T,U,V,z,b,he,hi⟩ :=
    a.maximal.choose a.standard a.aligned a.bound ht
  refine ⟨_,_,_,_,_,b,⟨a.standard,a.aligned,a.bound,he.full⟩,
    Or.inr (he.separated hi),ht,?_⟩
  intro i hi Q hn hs z
  obtain ⟨w,hw⟩ := pin_table h (ha (active_selected hi)) (T:=insert i Q)
    (mem_insert_self _ _) ((card_insert_le _ _).trans (by omega))
  let u (b : Bool) := Function.update z i b
  have he (b : Bool) : directedHamiltonian m (mix (insert i Q) (u b) w) = b :=
    (hw _).2.trans (by simp [u])
  refine ⟨_,_,(hw (u false)).1,(hw (u true)).1,?_,?_,G.out_change hc (by rw [he,he];decide)⟩
  · intro q hq
    simp [mix,u,hq,ne_of_mem_of_not_mem hq hn]
  intro q hq
  simp [mix,u,notMem_singleton.mp hq]

private lemma branch_cost {K k A B C : ℕ} (hK : 1 ≤ K)
    (h : k*K*(A+B) ≤ 2*C*K+2*C) : k*(A+B) ≤ 4*C := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK]

theorem Stop.structure_bound (a : D.Stop G P X Y)
    {z : BitString (m*m)}
    (b : G.Cluster (k*K) P S T U V z)
    (hr : G.Regular (k*K) P (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)))
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (h : Projects π B (request k K)) (ha : D.active ⊆ eligible B)
    (hK : P ≤ K) (hk : 0 < k)
    (hu : k*G.pressure X Y ≤ 14*C.size+k) :
    11*k*G.active.card ≤ 3*k*G.mass.card + 65000*k*((G.readyLabels (k*K) (X ∪ (S ∪ T)) (Y ∪ (U ∪ V))).card + T.card) +
      150000*C.size + 22000*k := by
  have h₁ : 2 ≤ K := a.positive.trans hK
  have h₂ : 1 ≤ K := by omega
  have hb : G.Bound K := fun g => (a.bound g).trans hK
  have hx : G.bounded K := fun g => (a.bounded g).trans hK
  let X' := X ∪ (S ∪ T)
  let Y' := Y ∪ (U ∪ V)
  have he : k*G.pressure X' Y' ≤ 14*C.size+k + 6*k*T.card := by
    linarith only [hu,Nat.mul_le_mul_left k (b.pressure X Y)]
  have h₅ := branch_cost h₂ (G.cost_bound (k*K) hx h₂)
  have h₆ : G.waste.card ≤ G.pressure X' Y' := by unfold pressure;omega
  obtain ⟨τ,hτ,hcut⟩ := G.pick_rim (k*K) X' Y' hk
  have hE : G.Escapes (k*K) P X' Y' τ := by
    refine ⟨hr,?_⟩
    intro i U he
    have h' := Nat.pow_le_pow_right (show 0 < k*K+1 by omega) hτ.le
    apply lt_of_le_of_lt (b:=span (k*K) k) (by unfold span;omega)
    exact he.exceeds hr hb hc h (a.active.trans ha) (by unfold request;omega)
  linarith only [h₅,he,hcut,Nat.zero_le (k*T.card),Nat.zero_le (k*(G.readyLabels (k*K) X' Y').card),
    Nat.zero_le (k*(G.costly (k*K)).card),Nat.zero_le C.size,
    Nat.zero_le k,Nat.mul_le_mul_left k h₆,Nat.mul_le_mul_left k G.waste_card.le,
    Nat.mul_le_mul_left k G.waste_card.ge,Nat.mul_le_mul_left k (G.ready_card (k*K) X' Y'),
    Nat.mul_le_mul_left k hE.branches,Nat.mul_le_mul_left k (G.selected_count (k*K) X' Y')]

end QGCT.Quantum.Residual.Frame
