module

public import QGCT.Quantum.PairedInstall

/-!
# Programming a finite list of readouts under the pairing condition
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Paired

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Scope
open QGCT.Quantum.Bridge Equiv.Perm

variable {m k : ℕ} {J : Type} {D X : Finset (Fin m)} {p a b u w v q d : Fin m}
    {R : Finset (Arc m)} {L S : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool}
    {key : Fin (m*m) → Fin (m*m)} {z : BitString (m*m)}
    {A : Device D X p R S read}

open scoped Classical

private lemma start (hs : X ⊆ D) (hp : p ∈ D) (hx : p ∉ X) (hq : q ∉ D)
    (hr : ∀ s : J, Menu D X (read s)) (L : Finset (Fin (m*m))) :
    Nonempty (Device (insert q D) X p (positions (insert q D) X p) L read) := by
  choose G hG using hr
  have hqx : q ∉ X := fun h => hq (hs h)
  refine ⟨⟨fun s x => graft D (fill X (G s) x) p q,hs.trans (subset_insert _ _),
    mem_insert_of_mem hp,hx,fun s x => (inserted hp hq).trans (hG s x),?_,?_,?_,?_⟩⟩
  · intro s x i j hi hj
    simp [graft,fill,ne_of_mem_of_not_mem hi hx,ne_of_mem_of_not_mem hi hqx,hi,hj,hs hj]
  · intro s t x y j _
    simp [graft]
  · intro s x y i j _ _ he
    unfold graft fill
    grind
  intro s t x i j hi hj hn _
  simp only [positions,mem_sdiff,mem_product,mem_erase] at hn
  unfold graft fill
  grind

def budget (k : ℕ) := width k + 5*(width k*width k)

theorem program (hX : X.card ≤ k) (hs : Supply L key (budget k))
    (z : BitString (m*m))
    (hr : ∀ D : Finset (Fin m), X ⊆ D → 2*(X.card+12) ≤ D.card →
      ∀ s : J, Menu D X (read s)) :
    ∃ p, ∃ T ⊆ L, ∃ B : Device univ X p ∅ T read, recorded B key z := by
  have hm := hs.space
  have hw : width k ≤ budget k := Nat.le_add_right _ _
  have hW : width k = 2*(k+12)+1 := rfl
  obtain ⟨D,hD,_,hcard⟩ := exists_subsuperset_card_eq (subset_univ X)
    (show X.card ≤ 2*(k+12) by omega) (by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨p,hp,hpx⟩ := exists_mem_notMem_of_card_lt_card
    (show X.card < D.card by omega)
  obtain ⟨q,hq⟩ := spare (D:=D) (by omega)
  let U := insert q D
  have hcard' : U.card = width k := by unfold U; rw [card_insert_of_notMem hq,hcard];rfl
  obtain ⟨A⟩ := start hD hp hpx hq (hr D hD (by omega)) ∅
  let R := positions U X p
  have hR : U.card+5*R.card ≤ budget k := by
    have hb : R.card ≤ U.card*U.card := by
      apply (card_le_card sdiff_subset).trans
      rw [card_product]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
    unfold budget
    rw [← hcard']
    omega
  have hport (t) (ht : t ∈ R) : t.1 ∈ U ∧ t.2 ∈ U ∧ t.1 ≠ p ∧ ¬ (t.1 ∈ X ∧ t.2 ∈ X) := by
    simp only [R,positions,mem_sdiff,mem_product,mem_erase] at ht
    exact ⟨ht.1.1.2,ht.1.2,ht.1.1.1,ht.2⟩
  exact ⟨p,Paired.install (A:=A) (z:=z) (by simp [recorded]) (empty_subset _) hs hport hR⟩

end QGCT.Quantum.Paired
