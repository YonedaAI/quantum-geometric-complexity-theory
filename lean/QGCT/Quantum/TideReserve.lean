module

public import QGCT.Quantum.TideSettle

/-!
# Simultaneous projections with a reserve of movable companions
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

open QGCT.Quantum.Residual.Tower
open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon

variable {m K k e t l : ℕ} {C : Circuit signature (m*m) 1}
    {π : BitString (m*m) → Prop} {i j : Fin (m*m)} {x y z : BitString (m*m)}
    {H F : Finset (Fin m)} {D : Frame C (allowed F) π} {g h q : Fin C.size}
    {a b : D.PairedCut k e} {L M T : Finset (D.PairedCut k e)}

open scoped Classical

namespace PairedCut

variable {μ : Fin (m*m) → Fin (m*m)} {N : Fin (m*m) → Finset (Fin (m*m))}


variable {d J : ℕ} {B : Finset (Fin m)}

lemma Prepared.guard (p : Prepared L μ N) (hb : D.Bound K)
    (he : e ≤ 9) (hk : 100 ≤ k) (hK : 2 ≤ K) (hi : i ∈ pivots L) :
    (vertices (alternatives μ N i)).card ≤ 30*(k*K) := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  have h : (alternatives μ N a.pivot).card ≤ a.pins.card+1+1 := by
    rw [alternatives,(p a ha).2]
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) _)
  apply (vertices_card _).trans
  have := Nat.mul_le_mul_right (k*K) (Nat.add_le_add_right he 2)
  have := Nat.mul_le_mul_right K (Nat.add_le_add_right he 3)
  have := Nat.mul_le_mul_right K hk
  have := a.fee hb
  omega

private lemma count_mono (k : ℕ) (hk : 1 ≤ k) : Monotone (count k) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [count]
  exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_left _ _)

theorem Prepared.reserve (p : Prepared L μ N) (pk : Packed L)
    (hρ : ∀ a ∈ L, a.mate ≠ back a.pivot)
    (a : Lift π B F J) (hb : D.Bound K) (ha : D.aligned) (hB : B.card ≤ K)
    (hs : D.active ⊆ arcInputs m) (R : Marks F l)
    (he : e ≤ 9) (hk : 100 ≤ k) (hK : 2 ≤ K)
    (ht : K + 60*(k*K) ≤ t)
    (hd : Residual.size (spread d l t) t ≤ J) (hm : J+J ≤ m)
    (hl : count (2*(Residual.size (spread d l t) t+t)) t*m < (pivots L).card) :
    ∃ H : Finset (Fin m), H.card ≤ K+30*(k*K) ∧
      Lift (Mated π H R (pivots L) μ N D.z) H (F \ R.pool) d := by
  have h₁ : pivots L ⊆ arcInputs m := pivot_sub.trans (raw_active.trans hs)
  have h₂ : (pivots L).image μ ⊆ arcInputs m := by
    rw [p.image]
    exact mate_sub.trans (raw_active.trans hs)
  have h₃ (i) (h : i ∈ pivots L) := p.guard hb he hk hK h
  have h₄ := lt_of_le_of_lt (Nat.mul_le_mul_right m
    (count_mono _ (by unfold Residual.size width;omega) (show 30*(k*K) ≤ t by omega))) hl
  obtain ⟨Z,hZ,ho⟩ := paired_supply h₁ h₂ (p.inj pk) h₃ h₄
  let H := B ∪ Z
  have hu : H.card ≤ K+30*(k*K) := (card_union_le _ _).trans (Nat.add_le_add hB hZ)
  refine ⟨H,hu,a.mated (H:=H) R subset_union_left (hu.trans (by omega))
    (fun i h => (h₃ i h).trans (by omega)) ?_ ?_ ?_ (p.inj pk)
    (by rw [p.image];exact pk.split) ?_ ?_ h₁ h₂ hd hm _⟩
  · intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    rw [(p _ hb).2]
    exact fun h => disjoint_left.mp b.free h (b.active b.pivot_mem)
  · intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    rw [(p _ hb).2]
    exact disjoint_left.mpr fun _ h => mem_compl.mp (screenPins_allowed ha h)
  · intro E h
    obtain ⟨u,v,h₁,h₂,h₃,h₄,h₅,h₆⟩ := ho E h
    exact ⟨u,v,h₁,h₂,h₃,h₄,h₅,fun _ h h' => mem_union_right _ (h₆ _ h h')⟩
  · intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    rw [(p _ hb).1]
    exact hρ _ hb
  intro i hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
  rw [(p _ hb).2,p.image]
  exact b.free.mono_right (mate_sub.trans raw_active)

end PairedCut

end QGCT.Quantum.Residual.Frame
