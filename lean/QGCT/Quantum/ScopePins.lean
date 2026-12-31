module

public import QGCT.Quantum.ThreeRows

/-!
# Local assignments for three designated variables

Each coordinate has a small collection of bits to prescribe when
testing it. An address must avoid every endpoint in the first two
collections, and conversely. The address can share endpoints with
arbitrarily many of its own prescribed bits.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics QGCT.Quantum.Switch

namespace QGCT.Quantum.Scope

variable {n m k : ℕ}

def vertices (T : Finset (Fin (m*m))) : Finset (Fin m) :=
  T.image (fun i => (finProdFinEquiv.symm i : Arc m).1) ∪
    T.image (fun i => (finProdFinEquiv.symm i : Arc m).2)

lemma vertices_card (T : Finset (Fin (m*m))) : (vertices T).card ≤ 2*T.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

lemma incident {T : Finset (Fin (m*m))} {p q : Fin m} (h : edge p q ∈ T) :
    p ∈ vertices T ∧ q ∈ vertices T :=
  ⟨mem_union_left _ (mem_image.mpr ⟨_,h,by rw [edge,Equiv.symm_apply_apply]⟩),
    mem_union_right _ (mem_image.mpr ⟨_,h,by rw [edge,Equiv.symm_apply_apply]⟩)⟩

def near (T : Finset (Fin (m*m))) :=
  ((vertices T ×ˢ univ) ∪ (univ ×ˢ vertices T)).image (finProdFinEquiv : Arc m ≃ _)

lemma near_card (T : Finset (Fin (m*m))) : (near T).card ≤ 4*T.card*m := by
  apply card_image_le.trans
  apply (card_union_le _ _).trans
  rw [card_product,card_product,card_univ,Fintype.card_fin,mul_comm m,← add_mul]
  exact Nat.mul_le_mul_right _ (by have := vertices_card T; omega)

lemma misses {T : Finset (Fin (m*m))} {p q : Fin m} (h : edge p q ∉ near T) :
    p ∉ vertices T ∧ q ∉ vertices T :=
  ⟨fun hp => h (mem_image_of_mem _ (mem_union_left _ (mem_product.mpr ⟨hp,mem_univ _⟩))),
    fun hq => h (mem_image_of_mem _ (mem_union_right _ (mem_product.mpr ⟨mem_univ _,hq⟩)))⟩

def pins (A : Fin n → Finset (Fin n)) (i j l : Fin n) :=
  (A i ∪ A j ∪ A l) \ {i,j,l}

def forbidden (A : Fin (m*m) → Finset (Fin (m*m))) (i : Fin (m*m)) :=
  near (insert i (A i))

lemma forbidden_card (A : Fin (m*m) → Finset (Fin (m*m))) (i : Fin (m*m)) (hi : (A i).card ≤ k) :
    (forbidden A i).card ≤ 4*(k+1)*m :=
  (near_card _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    ((card_insert_le _ _).trans (Nat.add_le_add_right hi 1))))

theorem test (A : Fin (m*m) → Finset (Fin (m*m))) (hm : 12*k+24 ≤ m)
    {i j l : Fin (m*m)} (hi : i ∈ arcInputs m) (hj : j ∈ arcInputs m) (hl : l ∈ arcInputs m)
    (hij : i ≠ j) (ci : (A i).card ≤ k) (cj : (A j).card ≤ k) (cl : (A l).card ≤ k)
    (hi₁ : i ∉ forbidden A l) (hi₂ : l ∉ forbidden A i)
    (hj₁ : j ∉ forbidden A l) (hj₂ : l ∉ forbidden A j) (z : BitString (m*m)) :
    ThreeRows (directedHamiltonian m) i j l (pins A i j l) z := by
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨g,d⟩,hgd,rfl⟩ := mem_image.mp hj
  obtain ⟨⟨b,e⟩,hbe,rfl⟩ := mem_image.mp hl
  let i := edge u v
  let j := edge g d
  let l := edge b e
  let U := insert i (A i)
  let G := insert j (A j)
  let B := insert l (A l)
  let P := vertices U ∪ vertices G
  let X := P ∪ ((vertices B).erase b).erase e
  have hm₁ : u ∉ vertices B ∧ v ∉ vertices B := misses hi₁
  have hm₂ : g ∉ vertices B ∧ d ∉ vertices B := misses hj₁
  have hm₃ : b ∉ vertices U ∧ e ∉ vertices U := misses hi₂
  have hm₄ : b ∉ vertices G ∧ e ∉ vertices G := misses hj₂
  have hb : b ∉ P := notMem_union.mpr ⟨hm₃.1,hm₄.1⟩
  have he : e ∉ P := notMem_union.mpr ⟨hm₃.2,hm₄.2⟩
  have h₁ := incident (show edge u v ∈ U from mem_insert_self _ _)
  have h₂ := incident (show edge g d ∈ G from mem_insert_self _ _)
  have hu : u ∈ X := mem_union_left _ (mem_union_left _ h₁.1)
  have hv : v ∈ X := mem_union_left _ (mem_union_left _ h₁.2)
  have hg : g ∈ X := mem_union_left _ (mem_union_right _ h₂.1)
  have hd : d ∈ X := mem_union_left _ (mem_union_right _ h₂.2)
  have hX : 2*(X.card+6) ≤ m := by
    have hu' : U.card ≤ k+1 := (card_insert_le _ _).trans (Nat.add_le_add_right ci 1)
    have hg' : G.card ≤ k+1 := (card_insert_le _ _).trans (Nat.add_le_add_right cj 1)
    have hb' : B.card ≤ k+1 := (card_insert_le _ _).trans (Nat.add_le_add_right cl 1)
    have hp : P.card ≤ (vertices U).card + (vertices G).card := card_union_le _ _
    have hx : X.card ≤ P.card + (vertices B).card := (card_union_le _ _).trans
      (Nat.add_le_add_left (card_le_card ((erase_subset _ _).trans (erase_subset _ _))) _)
    have := vertices_card U
    have := vertices_card G
    have := vertices_card B
    omega
  have hp {p q} (h : edge p q ∈ pins A i j l) :
      (p ∈ P ∧ q ∈ P) ∨ (p ∈ vertices B ∧ q ∈ vertices B) := by
    rcases mem_union.mp (mem_sdiff.mp h).1 with ha | ha
    · rcases mem_union.mp ha with h' | h'
      · have ht := incident (show edge p q ∈ U from mem_insert_of_mem h')
        exact Or.inl ⟨mem_union_left _ ht.1,mem_union_left _ ht.2⟩
      have ht := incident (show edge p q ∈ G from mem_insert_of_mem h')
      exact Or.inl ⟨mem_union_right _ ht.1,mem_union_right _ ht.2⟩
    exact Or.inr (incident (mem_insert_of_mem ha))
  have sub : vertices B ⊆ insert e (insert b X) := by
    intro p h
    by_cases h₁ : p = b <;> by_cases h₂ : p = e <;> simp [X,h₁,h₂,h]
  have sub' : P ⊆ insert e (insert b X) :=
    fun _ h => mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ h))
  refine safe_graph (u:=u) (v:=v) (g:=g) (d:=d) (b:=b) (e:=e) hu hv hg hd (mem_activeArcs.mp huv).1 (mem_activeArcs.mp hgd).1
    (fun h => hij (congrArg finProdFinEquiv h)) (by simp [X,hb]) (by simp [X,he])
    (mem_activeArcs.mp hbe).1 hX ?_ ⟨by simp [pins],by simp [pins],by simp [pins],?_,?_⟩ z
  · intro p q h
    exact (hp h).elim (fun h => ⟨sub' h.1,sub' h.2⟩) (fun h => ⟨sub h.1,sub h.2⟩)
  · intro p q h h' hq
    rcases hp h with ha | ha
    · exact he (hq ▸ ha.2)
    exact h'.elim (fun ht => hm₁.1 (ht ▸ ha.1)) (fun ht => hm₂.1 (ht ▸ ha.1))
  intro p q h ht
  rcases hp h with ha | ha
  · exact (hb (ht ▸ ha.1)).elim
  exact ⟨fun hq => hm₁.2 (hq ▸ ha.2),fun hq => hm₂.2 (hq ▸ ha.2)⟩

end QGCT.Quantum.Scope
