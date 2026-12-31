module

public import QGCT.Quantum.TokenAveraging

/-!
# Quadratic set intersection in directed Hamiltonicity

On every partition of the adjacency bits there is an exact intersection
subproblem with at least one position per 31 minority nonloop arcs, for
at least 32 vertices. A balanced partition gives at least m²/64 positions.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics QGCT.Quantum.ArcCut

namespace QGCT.Quantum.Token
open Node

variable {m a b k : ℕ} {D : Finset (Fin (m*m))}

def EmbedsIntersection (D : Finset (Fin (m*m))) (k : ℕ) : Prop :=
  ∃ encode : Finset (Fin k) → BitString (m*m), ∀ X Y,
    directedHamiltonian m (mix D (encode X) (encode Y)) = true ↔ ¬Disjoint X Y

lemma of_positions {I P : Type} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]
    {g : Node I P ≃ Fin m} {σ : Perm P} (hσ : σ.IsCycleOn Set.univ)
    {S : Finset (I × P)} (hs : ∀ j ∈ S, Split g σ D j) :
    EmbedsIntersection D S.card := by
  let e : Fin S.card ↪ I × P := S.equivFin.symm.toEmbedding.trans ⟨_,Subtype.val_injective⟩
  have h (X : Finset (Fin S.card)) : X.map e ⊆ S := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_map.mp hj
    exact (S.equivFin.symm i).property
  refine ⟨fun X => encode g σ (X.map e),fun X Y => ?_⟩
  rw [intersection _ _ _ hσ hs (h X) (h Y),disjoint_map]

theorem embed_count (D : Finset (Fin (m*m))) (hsize : 5*a+b+1 = m) (hb : 2 ≤ b) :
    ∃ k, a*b*((m*m-9*m)*small D) ≤ m^4*k ∧ EmbedsIntersection D k := by
  let g : Node (Fin a) (Fin b) ≃ Fin m :=
    Fintype.equivFinOfCardEq (by rw [card,Fintype.card_fin,Fintype.card_fin,hsize])
  obtain ⟨σ,hσ,_⟩ := (univ : Finset (Fin b)).exists_cycleOn
  rw [coe_univ] at hσ
  have hne (p : Fin b) : p ≠ σ p := by
    obtain ⟨q,_,hq⟩ := exists_mem_ne (s := (univ : Finset (Fin b))) (by simp; omega) p
    intro h
    exact hq ((hσ.2 (Set.mem_univ p) (Set.mem_univ q)).eq_of_left h.symm).symm
  let z : Fin a × Fin b → Quad m := fun j =>
    ((g (port j.2),g (c j.1)),(g (d j.1),g (port (σ j.2))))
  have hz (j) : distinct (z j) := by simp [distinct,separate,z,hne]
  obtain ⟨τ,hτ⟩ := Token.exists_relabel D z hz
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hτ
  let S := univ.filter fun j => mapQuad τ (z j) ∈ opposite D
  refine ⟨S.card,(Nat.mul_le_mul_left _ (opposite_count D)).trans hτ,
    of_positions (g := g.trans τ) (S := S) hσ (fun j hj => ?_)⟩
  exact (mem_opposite.mp (mem_filter.mp hj).2).2

private lemma sizes (hm : 32 ≤ m) :
    ∃ a b, 5*a+b+1 = m ∧ 2 ≤ b ∧ m*m ≤ 22*(a*b) := by
  let a := (m+4)/10
  let b := m-1-5*a
  have h₁ : 10*a ≤ m+4 := by unfold a; omega
  have h₂ : m ≤ 10*a+5 := by unfold a; omega
  have he : 5*a+b+1 = m := by unfold b; omega
  refine ⟨a,b,he,by omega,?_⟩
  have h₃ := Nat.mul_le_mul_left (m+4-10*a) h₂
  have h₄ := Nat.sub_add_cancel h₁
  have h₅ : m*m ≤ 20*(a*b) + 2*m + 24 := by
    linarith only [h₁,h₃,congrArg (fun x => x*m) h₄,congrArg (fun x => x*(10*a+5)) h₄,
      congrArg (fun x => 20*a*x) he]
  linarith only [h₅,hm,Nat.mul_le_mul_right m hm]

theorem embeds (D : Finset (Fin (m*m))) (hm : 32 ≤ m) :
    ∃ k, small D ≤ 31*k ∧ EmbedsIntersection D k := by
  obtain ⟨a,b,he,hb,hs⟩ := sizes hm
  obtain ⟨k,hk,h⟩ := embed_count D he hb
  refine ⟨k,?_,h⟩
  have hh : 23*(m*m) ≤ 32*(m*m-9*m) := by
    have := Nat.mul_le_mul_right m hm
    omega
  have hu := Nat.mul_le_mul_right (small D) (Nat.mul_le_mul hs hh)
  have : 0 < m := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 23*m^4 by positivity)
  linarith only [hk,hu,Nat.zero_le (m^4*k)]

theorem balanced (hD : Balanced D) (hm : 32 ≤ m) :
    ∃ k, m*m ≤ 64*k ∧ EmbedsIntersection D k := by
  obtain ⟨k,hk,h⟩ := embeds D hm
  refine ⟨k,?_,h⟩
  have he := active_sum D
  have hh : m*(m-1)+m = m*m := by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_add_cancel (Nat.le_mul_self m)]
  unfold BooleanSemantics.Balanced at hD
  unfold small at hk
  have := Nat.mul_le_mul_right m hm
  omega

end QGCT.Quantum.Token
