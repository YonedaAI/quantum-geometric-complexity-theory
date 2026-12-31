module

public import QGCT.Quantum.ShieldPlacement

/-!
# Compressing a traversal in the presence of arbitrary dirty arcs

Outside the marked cutting points a private clean successor forces
the common path. Every remaining dirty connection joins a marked
row to a marked column. The color map transfers transitivity from
a spanning cycle to the nine labels.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Shield

variable {m : ℕ} {X : Finset (Fin m)} {a v g d b e : Fin m}
    {u : Label} {p : Label ↪ Fin m} {P Q ρ : Perm (Fin m)}

structure Alternate (p : Label ↪ Fin m) (Q P : Perm (Fin m)) : Prop where
  cycle : P.IsCycleOn Set.univ
  change : ∀ i, P (p i) = Q (p (turn i))
  fixed : ∀ z ∉ cuts p, P z = Q z

namespace Placed

variable (h : Placed X a v g d b e u p Q)
include h

lemma alternate : ∃ P, Alternate p Q P := by
  obtain ⟨P,hP,ht,ho⟩ := h.cycle.second
  exact ⟨P,mem_cyclesOn_univ.mp hP,ht,ho⟩

private lemma key {x : Fin m} (hx : x ∈ X ∪ cuts p) (hq : Q x ∈ X) :
    x = p u ∨ x = p 1 ∨ x = p 5 := by
  have hm : x ∈ ({p u,p 1,p 5} : Finset (Fin m)) :=
    by_contra fun hn => h.isolated _ hx hn (mem_union_left _ hq)
  simpa only [mem_insert,mem_singleton] using hm

lemma first_dirty {x : Fin m} (hx : x ∈ X) (hq : Q x ∈ X) :
    (x = a ∧ Q x = v) ∨ (x = b ∧ Q x = e) := by
  rcases h.key (mem_union_left _ hx) hq with rfl | rfl | rfl
  · exact Or.inl ⟨h.data,h.left⟩
  · have hu : (1 : Label) = u := by have := h.clean _ hx; grind
    rw [hu]
    exact Or.inl ⟨h.data,h.left⟩
  exact Or.inr ⟨h.test,h.address⟩

lemma second_dirty (hP : Alternate p Q P) {x : Fin m} (hx : x ∈ X) (hp : P x ∈ X) :
    x = g ∧ P x = d := by
  have hc : x ∈ cuts p := by
    by_contra hn
    rw [hP.fixed _ hn] at hp
    rcases h.key (mem_union_left _ hx) hp with rfl | rfl | rfl <;> exact hn (mem_cuts _ _)
  obtain ⟨i,_,rfl⟩ := mem_image.mp hc
  rw [hP.change] at hp ⊢
  have hi := h.clean i hx
  have he := h.key (mem_union_right _ (mem_cuts _ _)) hp
  simp only [EmbeddingLike.apply_eq_iff_eq] at he
  have hu := h.entry
  unfold Entry at hu
  have h₁ : turn 1 = 2 := rfl
  have h₃ : turn 3 = 4 := rfl
  have h₅ : turn 5 = 6 := rfl
  have heq : i = 0 := by grind
  rw [heq]
  exact ⟨h.other,h.right⟩

omit h in
private lemma transit (hl : Layout p univ Q) (hc : ρ.IsCycleOn Set.univ)
    (hf : ∀ x ∉ cuts p, ρ x = Q x) {t : Label → Label}
    (ht : ∀ i, ρ (p i) = Q (p (t i))) : Full t := by
  obtain ⟨c,hc₁,hc₂,hc₃⟩ := hl.colors
  rintro W ⟨i,hi⟩ hW
  apply eq_univ_of_forall
  intro j
  have step (x : Fin m) (hx : c x ∈ W) : c (ρ x) ∈ W := by
    by_cases h : x ∈ cuts p
    · obtain ⟨k,_,rfl⟩ := mem_image.mp h
      rw [ht,hc₂]
      exact hW k ((hc₁ k) ▸ hx)
    rw [hf x h,hc₃ x h]
    exact hx
  have hm (n : ℕ) : c ((ρ^n) (p i)) ∈ W := by
    induction n with
    | zero => simpa only [pow_zero,one_apply,hc₁] using hi
    | succ n ih => rw [pow_succ',Perm.mul_apply]; exact step _ ih
  obtain ⟨n,hn⟩ := (hc.2 (Set.mem_univ (p i)) (Set.mem_univ (p j))).exists_nat_pow_eq
  simpa only [hn,hc₁] using hm n

theorem survives (hP : Alternate p Q P) (hc : ρ.IsCycleOn Set.univ)
    (hs : ∀ x, ρ x = Q x ∨ ρ x = P x ∨ (x ∈ X ∧ ρ x ∈ X)) :
    (ρ a = v ∧ ρ b = e) ∨ ρ g = d := by
  have fixed (x : Fin m) (hx : x ∉ cuts p) : ρ x = Q x := by
    rcases hs x with he | he | ⟨hd,_⟩
    · exact he
    · exact he.trans (hP.fixed _ hx)
    obtain ⟨y,hy⟩ := ρ.surjective (Q x)
    rcases hs y with he | he | ⟨_,hd'⟩
    · exact (Q.injective (he.symm.trans hy)) ▸ hy
    · exact (P.injective (he.symm.trans (hy.trans (hP.fixed _ hx).symm))) ▸ hy
    rcases h.key (mem_union_left _ hd) (hy ▸ hd') with rfl | rfl | rfl <;>
      exact (hx (mem_cuts _ _)).elim
  have words (i : Label) : ∃ j, ρ (p i) = Q (p j) := by
    let x := Q.symm (ρ (p i))
    have he : Q x = ρ (p i) := Q.apply_symm_apply _
    have hm : x ∈ cuts p := by
      by_contra hn
      exact hn ((ρ.injective ((fixed x hn).trans he)).symm ▸ mem_cuts _ _)
    obtain ⟨j,_,hj⟩ := mem_image.mp hm
    exact ⟨j,by rw [hj,he]⟩
  choose t ht using words
  have hi : Function.Injective t := by
    intro i j he
    apply p.injective
    apply ρ.injective
    rw [ht,ht,he]
  have ha (i) : Admissible i (t i) := by
    rcases hs (p i) with he | he | ⟨h₁,h₂⟩
    · exact Or.inl (p.injective (Q.injective ((ht i).symm.trans he)))
    · rw [hP.change] at he
      exact Or.inr (Or.inl (p.injective (Q.injective ((ht i).symm.trans he))))
    rw [ht] at h₂
    have he := h.key (mem_union_right _ (mem_cuts _ _)) h₂
    simp only [EmbeddingLike.apply_eq_iff_eq] at he
    have h₀ := h.clean i h₁
    have hu := h.entry
    unfold Entry at hu
    unfold Admissible
    grind
  by_cases hy : t 0 = 1
  · right
    rw [← h.other,ht,hy,h.right]
  obtain ⟨h₀,h₁,h₃,h₅⟩ := force ha hi (transit h.cycle hc fixed ht) hy
  have hu : t u = u := by have := h.entry; unfold Entry at this; grind
  left
  rw [← h.data,← h.test,ht,ht,hu,h₅,h.left,h.address]
  exact ⟨rfl,rfl⟩

end Placed
end QGCT.Quantum.Shield
