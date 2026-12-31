module

public import QGCT.Quantum.TideWeighted

/-!
# Charging the support of all paired terminal cuts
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

variable {D G : Frame C (allowed F) π}

private lemma tide_cost {K k A B C : ℕ} (hK : 1 ≤ K)
    (h : k*K*(A+B) ≤ 2*C*K+2*C) : k*(A+B) ≤ 4*C := by
  apply le_of_mul_le_mul_left _ (show 0 < K from hK)
  linarith only [h,Nat.mul_le_mul_left C hK]

private lemma reverse_inj : Function.Injective (back (m:=m)) := by
  have h : Function.Involutive (back (m:=m)) := by
    intro i
    obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective i
    exact (congrArg back (back_edge u v)).trans (back_edge _ _)
  exact h.injective

theorem Stop.tide (a : D.Stop G P X Y)
    {X' : Finset (Fin (m*m))} {Y' : Finset (Fin C.size)} {r s : ℕ}
    (b : G.Supply (k*K) P X Y X' Y' r s) (c : G.Fortified (k*K) P X' Y')
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (h : Projects π B (request k K)) (ha : D.active ⊆ eligible B)
    (hK : 8*P ≤ K) (hlarge : 100 ≤ K) (hk : 0 < k) (hm : 1 ≤ m)
    (hu : k*G.pressure X Y ≤ 14*C.size+k) :
    ∃ S T U V z f μ ν R, G.Dispatch (k*K) (8*P) S T U V z f μ ν ∧
      PairedCut.Packed (R : Finset (G.PairedCut (k*K) 9)) ∧
      (∀ a ∈ R, a.mate ≠ back a.pivot) ∧
      23*k*G.active.card ≤ 6*k*G.mass.card +
        5000000000*k*(Supply.defect G (k*K) X' Y' r s + T.card + R.card) +
        5000000000*C.size + 500000000*k*m := by
  have h₁ : 2 ≤ K := a.positive.trans (by omega)
  have h₂ : 1 ≤ K := by omega
  have hb : G.Bound K := fun g => (a.bound g).trans (by omega)
  have hx : G.bounded K := fun g => (a.bounded g).trans (by omega)
  have he := Nat.mul_le_mul_left k b.pressure
  have h₅ := tide_cost h₂ (G.cost_bound (k*K) hx h₂)
  have h₆ : G.waste.card ≤ G.pressure X Y := by unfold pressure;omega
  have h₇ : (allowed F)ᶜ.card ≤ m := by
    rw [allowed,compl_compl]
    exact card_image_le.trans (card_le_univ _ |>.trans_eq (Fintype.card_fin m))
  have hP : 1 ≤ P := by have := a.positive;omega
  have hk' : 100 ≤ k*K := hlarge.trans (Nat.le_mul_of_pos_left K hk)
  obtain ⟨R,X₀,Y₀,hR,hρ,hx₀,hy₀,hn₀,hp₀⟩ := G.pack_paired (k*K) 9 back X' Y'
  obtain ⟨S,T,U,V,z,f,μ,ν,N,M,dispatch,hr,hclean,hx₁,hy₁,hs,hp⟩ :=
    (c.shrink hx₀ hy₀).ridge hP
  have hs₀ := card_le_card (singles_sub (k:=k*K) (D:=G) hx₀ hy₀)
  refine ⟨S,T,U,V,z,f,μ,ν,R,dispatch,hR,hρ,?_⟩
  have hw := hr.broad hc h (a.active.trans ha)
    (by unfold request;have := Nat.mul_le_mul_left (k*K) hK;omega)
  obtain ⟨τ,hτ,hcut⟩ := G.pick_rim (k*K) N M hk
  have hE : G.Escapes (k*K) P N M τ := by
    refine ⟨hr.toRegular,?_⟩
    intro i U he
    have h' := Nat.pow_le_pow_right (show 0 < k*K+1 by omega) hτ.le
    apply lt_of_le_of_lt (b:=span (k*K) k) (by unfold span;omega)
    exact he.exceeds hr.toRegular hb hc h (a.active.trans ha) (by unfold request;omega)
  unfold Supply.defect
  linarith only [h₅,he,hu,hcut,Nat.zero_le (k*r),Nat.zero_le (k*s),
    Nat.zero_le (k*T.card),Nat.zero_le (k*R.card),Nat.zero_le (k*(G.blocked (k*K)).card),
    Nat.zero_le (k*(G.readyLabels (k*K) X' Y').card),
    Nat.zero_le (k*(G.costly (k*K)).card),Nat.zero_le C.size,Nat.zero_le k,
    Nat.le_mul_of_pos_right k hm,Nat.mul_le_mul_left k h₆,
    Nat.mul_le_mul_left k G.waste_card.le,Nat.mul_le_mul_left k G.waste_card.ge,
    Nat.mul_le_mul_left k (G.ready_card (k*K) X' Y'),Nat.mul_le_mul_left k hs,
    Nat.mul_le_mul_left k hp,Nat.mul_le_mul_left k hp₀,Nat.mul_le_mul_left k hs₀,Nat.mul_le_mul_left k h₇,
    Nat.mul_le_mul_left k (hE.tide hr hw hk' hP hclean (hn₀.mono hx₁ hy₁) reverse_inj),
    Nat.mul_le_mul_left k (G.selected_count (k*K) N M)]

end QGCT.Quantum.Residual.Frame
