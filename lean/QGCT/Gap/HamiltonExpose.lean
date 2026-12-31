module

public import QGCT.Gap.HamiltonShrink

/-!
# One row of Hamiltonian existence

Choose two possible successors v,w of u. Expose all other
outgoing arcs of u. At each leaf the same restriction shrinks
the active graph by one vertex and charges all remaining free
arcs involving the contracted tail and head.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Cut.Hamilton

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Support Equiv BooleanSemantics

variable {m : ℕ} {U A : Finset (Fin m)} {u v w i j : Fin m}
  {σ : Equiv.Perm (Fin m)} {x : BitString (m*m)} {z : BitString m}

structure Plan (U : Finset (Fin m)) (u v w : Fin m) : Prop where
  hu : u ∈ U
  hv : v ∈ U
  hw : w ∈ U
  huv : u ≠ v
  huw : u ≠ w
  hwv : w ≠ v

def heads (U : Finset (Fin m)) (u v w : Fin m) := ((U.erase u).erase v).erase w

theorem mem_heads : i ∈ heads U u v w ↔ i ≠ w ∧ i ≠ v ∧ i ≠ u ∧ i ∈ U := by
  simp only [heads,mem_erase]

theorem plan_exists (h : 3 ≤ U.card) : ∃ u v w, Plan U u v w := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨v,hv,w,hw,hvw⟩ := one_lt_card.mp
    (show 1 < (U.erase u).card by rw [card_erase_of_mem hu]; omega)
  exact ⟨u,v,w,hu,(mem_erase.mp hv).2,(mem_erase.mp hw).2,
    (mem_erase.mp hv).1.symm,(mem_erase.mp hw).1.symm,hvw.symm⟩

theorem heads_card (p : Plan U u v w) : (heads U u v w).card = U.card-3 := by
  have hv := mem_erase.mpr ⟨p.huv.symm,p.hv⟩
  have hw := mem_erase.mpr ⟨p.hwv,mem_erase.mpr ⟨p.huw.symm,p.hw⟩⟩
  rw [heads,card_erase_of_mem hw,card_erase_of_mem hv,card_erase_of_mem p.hu]
  omega

theorem expose (p : Plan U u v w) : Exposure (heads U u v w) (arc u) (row U u) := by
  constructor
  · intro A ha z
    exact surjective_of_uses (outgoing p.hu p.hv p.huv
      (fun h => (mem_heads.mp (ha h)).2.1 rfl) z)
  · intro A _ z i hi
    obtain ⟨hi,he⟩ := mem_sdiff.mp hi
    obtain ⟨_,_,h,hi⟩ := mem_heads.mp hi
    exact outgoing p.hu hi h.symm he z
  intro A _ z i hi b
  exact ⟨_,row_next U u z (mem_sdiff.mp hi).2 b⟩

theorem pinned_in (u v i : Fin m) : Pinned (inflate u v) (arc i v) :=
  constant (a := decide (i = u)) (funext fun _ => by simp)

theorem pinned_out (u v j : Fin m) : Pinned (inflate u v) (arc u j) :=
  constant (a := decide (j = v)) (funext fun _ => by by_cases h : j = v <;> simp [h])

theorem pinned_back (h : u ≠ v) : Pinned (inflate u v) (arc v u) :=
  constant (a := false) (funext fun _ => by simp [h])

theorem row_bill (p : Plan U u v w) (h : 3 ≤ U.card) (z : BitString m) :
    U.card + 1 ≤ (paid (inflate u v) {row U u (heads U u v w) z}).card := by
  let D := heads U u v w
  let S := paid (inflate u v) {row U u D z}
  have hv : v ∉ D := fun h => (mem_heads.mp h).2.1 rfl
  have hw : w ∉ D := fun h => (mem_heads.mp h).1 rfl
  have hl : Live (inflate u v) (row U u D z) :=
    live_of_surjective (contraction p.hu p.hv p.huv (by rw [card_erase_of_mem p.hv]; omega) hv z)
      (graph_surjective (by rw [card_erase_of_mem p.hv]; omega))
  let J := (U.erase v).image (fun i => arc i v)
  have hj : J ⊆ S := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    refine charge (pinned_in _ _ _) (Set.mem_singleton _) ?_ hl
    by_cases hiu : i = u
    · subst i
      exact outgoing p.hu p.hv p.huv hv z
    exact incoming p.hu p.hv p.hw p.huv p.huw p.hwv hw (mem_erase.mp hi).2 hiu
      (mem_erase.mp hi).1 z
  have hi : arc u w ∈ S := charge (pinned_out _ _ _) (Set.mem_singleton _)
    (outgoing p.hu p.hw p.huw hw z) hl
  have hr : arc v u ∈ S := charge (pinned_back p.huv) (Set.mem_singleton _)
    (reverse p.hu p.hv p.hw p.huv p.huw p.hwv hw z) hl
  have ht := card_le_card (insert_subset_iff.mpr
    ⟨hr,insert_subset_iff.mpr ⟨hi,hj⟩⟩)
  have hj' : J.card = U.card-1 := by
    have hin : Function.Injective (fun i => arc i v) := fun _ _ h => (arc_eq.mp h).1
    unfold J
    rw [card_image_of_injective _ hin,card_erase_of_mem p.hv]
  have hj₁ : arc v u ∉ insert (arc u w) J := by
    simp [J,p.huv.symm]
  have hj₂ : arc u w ∉ J := by simp [J,p.hwv.symm]
  rw [card_insert_of_notMem hj₁,card_insert_of_notMem hj₂,hj'] at ht
  change U.card+1 ≤ S.card
  omega

theorem row_step {N c : ℕ} (p : Plan U u v w) (h : 3 ≤ U.card)
    (hc : Bound (graph (U.erase v)) N c) :
    Bound (graph U) N (c+N*(U.card+1)+(U.card-3)*((3*N+1)/2)) := by
  have hs : 2 ≤ (U.erase v).card := by rw [card_erase_of_mem p.hv]; omega
  have ht (z) : Bound (row U u (heads U u v w) z) N (c+N*(U.card+1)) :=
    hc.restrict (inflate_simple u v)
      (contraction p.hu p.hv p.huv hs (fun hv => (mem_heads.mp hv).2.1 rfl) z)
      (graph_surjective hs) (row_bill p h z)
  simpa only [row_empty,heads_card p] using (expose p).bound ht (fun _ => false)

end QGCT.Gap.Slices.Cut.Hamilton
