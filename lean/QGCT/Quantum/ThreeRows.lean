module

public import QGCT.Quantum.SwitchGraph

/-!
# A three-row test against one-bit compression

No single Boolean message computed without y can communicate
(x AND y) OR z. For Hamiltonian cycle the third coordinate y can
be chosen from any sufficiently large set of remaining arcs.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Switch

variable {n m : ℕ} {f : BooleanFunction n} {i j l : Fin n} {R : Finset (Fin n)}
  {z : BitString n}

private lemma two_values (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem ThreeRows.no_compression (h : ThreeRows f i j l R z)
    (hi : i ∉ R) (hj : j ∉ R) (hl : l ∉ R) (v : BitString n → Bool)
    (hbefore : ∀ x y, (∀ p, p ≠ l → x p = y p) → v x = v y)
    (hafter : ∀ x y, (∀ p, p ≠ i → p ≠ j → x p = y p) →
      (∀ p ∈ R, x p = z p) → v x = v y → f x = f y) : False := by
  obtain ⟨w, hw, hf⟩ := h
  let code := fun a b => v (table i j l w a b false)
  have hv (a b c : Bool) : v (table i j l w a b c) = code a b := by
    apply hbefore
    intro p hp
    simp [table, hp]
  have test (a b a' b' c : Bool) (he : code a b = code a' b') :
      ((a && c) || b) = ((a' && c) || b') := by
    rw [← hf, ← hf]
    apply hafter
    · intro p hp hp'
      simp [table, hp, hp']
    · intro p hp
      have hpi : p ≠ i := fun h => hi (h ▸ hp)
      have hpj : p ≠ j := fun h => hj (h ▸ hp)
      have hpl : p ≠ l := fun h => hl (h ▸ hp)
      simp [table,hpi,hpj,hpl,hw p hp]
    · rw [hv, hv, he]
  rcases two_values (code false false) (code true false) (code false true) with he | he | he
  · exact Bool.false_ne_true (test _ _ _ _ true he)
  · exact Bool.false_ne_true (test _ _ _ _ false he)
  · exact Bool.false_ne_true (test _ _ _ _ false he)

/-- For every ordered pair of different protected bits and any mask
of at most k additional bits, any set larger than t supplies a test. -/
def Testable (f : BooleanFunction n) (E : Finset (Fin n)) (k t : ℕ) : Prop :=
  ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∀ R : Finset (Fin n), i ∉ R → j ∉ R → R.card ≤ k →
    ∀ L : Finset (Fin n), L ⊆ E → t < L.card → ∀ z : BitString n,
    ∃ l ∈ L, l ∉ R ∧ ThreeRows f i j l R z

theorem hamiltonian_testable {k : ℕ} (hm : 4*k+20 ≤ m)
    {E : Finset (Fin (m*m))} (hE : E ⊆ arcInputs m) :
    Testable (directedHamiltonian m) E k ((4*k+8)*m) := by
  intro i hi j hj hij R hr hs hcard L hL hsize z
  obtain ⟨⟨u,v⟩, hu, rfl⟩ := mem_image.mp (hE hi)
  obtain ⟨⟨g,d⟩, hg, rfl⟩ := mem_image.mp (hE hj)
  let A := R.image (fun t => (finProdFinEquiv.symm t : Arc m).1)
  let H := R.image (fun t => (finProdFinEquiv.symm t : Arc m).2)
  let X := insert u (insert v (insert g (insert d (A ∪ H))))
  have hx : X.card ≤ 2*k+4 := by
    have ha : A.card ≤ R.card := card_image_le
    have hh : H.card ≤ R.card := card_image_le
    have := card_union_le A H
    have := card_insert_le d (A ∪ H)
    have := card_insert_le g (insert d (A ∪ H))
    have := card_insert_le v (insert g (insert d (A ∪ H)))
    have := card_insert_le u (insert v (insert g (insert d (A ∪ H))))
    unfold X
    omega
  have hcoord (p q : Fin m) (h : edge p q ∈ R) : p ∈ X ∧ q ∈ X := by
    have hp : p ∈ A := mem_image.mpr ⟨_, h, by rw [edge,Equiv.symm_apply_apply]⟩
    have hq : q ∈ H := mem_image.mpr ⟨_, h, by rw [edge,Equiv.symm_apply_apply]⟩
    simp [X,hp,hq]
  let bad := ((X ×ˢ univ) ∪ (univ ×ˢ X)).image (finProdFinEquiv : Arc m ≃ _)
  have hbad : bad.card ≤ (4*k+8)*m := by
    refine card_image_le.trans ((card_union_le _ _).trans ?_)
    rw [card_product, card_product, card_univ, Fintype.card_fin, mul_comm m, ← add_mul]
    exact Nat.mul_le_mul_right m (by omega)
  obtain ⟨l, hl, hl'⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_lt hsize)
  obtain ⟨⟨b,e⟩,hb,rfl⟩ := mem_image.mp (hE (hL hl))
  have hbx : b ∉ X := fun h => hl' (mem_image_of_mem _ (mem_union_left _
    (mem_product.mpr ⟨h, mem_univ e⟩)))
  have hex : e ∉ X := fun h => hl' (mem_image_of_mem _ (mem_union_right _
    (mem_product.mpr ⟨mem_univ b, h⟩)))
  refine ⟨_,hl,fun h => hbx (hcoord b e h).1,?_⟩
  exact graph (X := X) (by simp [X]) (by simp [X]) (by simp [X]) (by simp [X])
    (mem_activeArcs.mp hu).1 (mem_activeArcs.mp hg).1
    (fun heq => hij (congrArg finProdFinEquiv heq)) hbx hex (mem_activeArcs.mp hb).1
    (by omega) hcoord hr hs z

end QGCT.Quantum.Switch
