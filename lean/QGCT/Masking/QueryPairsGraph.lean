module

public import QGCT.Masking.QueryPairsOrbit

/-!
# Deletion and contraction of coincidence constraints

Edges specify tuple diagonals where coefficient functions vanish.
To add one edge, restrict a primitive to its diagonal, fill the
resulting cycle on the contracted graph and lift the filling to the
whole orbit of that diagonal.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open scoped Classical

namespace Coherent.Pairs

open Chain

variable {n k : ℕ} {F : System n k} {E : Finset (Edge k)}

def shrink (p : Edge k) (E : Finset (Edge k)) :=
  E.image fun e => (route p e.1,route p e.2)

def along (p : Edge k) (F : System n k) : System n k :=
  fun x => Finsupp.filter (fun L => Related L (x p.1) (x p.2)) (F x)

theorem along_apply (p : Edge k) (F : System n k) (x : Tuple n k) (L : List (Dir n)) :
    along p F x L = if Related L (x p.1) (x p.2) then F x L else 0 :=
  Finsupp.filter_apply ..

theorem along_self {p : Edge k} {x : Tuple n k} (h : x p.1 = x p.2) :
    along p F x = F x := by
  ext L
  simp [along_apply,h,Related.refl]

theorem Stable.along (h : Stable F) (p : Edge k) : Stable (Pairs.along p F) := by
  intro L a ha e x
  have h₁ := related_move ha e x p.1
  have h₂ := related_move ha e x p.2
  have hh : Related L (move a.val e x p.1) (move a.val e x p.2) ↔ Related L (x p.1) (x p.2) :=
    ⟨fun hu => (h₁.symm.trans hu).trans h₂,fun hu => (h₁.trans hu).trans h₂.symm⟩
  simp only [along_apply,hh,h L a ha]

theorem Avoids.restrict (h : Avoids F E) (p : Edge k) :
    Avoids (fun x => F (identify p x)) (shrink p E) := by
  intro x b hb he
  obtain ⟨e,he',rfl⟩ := mem_image.mp hb
  exact h _ _ he' he

theorem Avoids.lift {p : Edge k} (h : Avoids F (shrink p E)) (hs : Stable F) :
    Avoids (along p F) E := by
  intro x e he hx
  ext L
  rw [along_apply]
  split
  · rename_i hr
    have hu (i) : Related L (x (route p i)) (x i) := by
      by_cases hi : i = p.1
      · subst i; simpa [route] using hr.symm
      simpa [route,hi] using Related.refl L (x i)
    have hv : Related L (x (route p e.1)) (x (route p e.2)) :=
      ((hu e.1).trans (by rw [hx]; exact Related.refl _ _)).trans (hu e.2).symm
    exact h.related hs x (mem_image_of_mem _ he) hv
  rfl

theorem Exact.insert {p : Edge k} (h₁ : Exact n E) (h₂ : Exact n (shrink p E)) :
    Exact n (insert p E) := by
  intro F hF hE hz
  obtain ⟨G,hG,he,hb⟩ := h₁ F hF (fun x e h => hE x e (mem_insert_of_mem h)) hz
  have hc : Cycle (fun x => G (identify p x)) :=
    fun x => (hb _).trans (hE _ p (mem_insert_self ..) (identify_pair p x))
  obtain ⟨Y,hY,hy,hδ⟩ := h₂ _ (hG.identify p) (he.restrict p) hc
  refine ⟨fun x => G x - boundary (along p Y x),hG.sub (hY.along p).bound,?_,?_⟩
  · intro x e h hx
    change G x - boundary (along p Y x) = 0
    rcases mem_insert.mp h with rfl|h
    · rw [along_self hx,hδ,identify_self hx,sub_self]
    rw [he x e h hx,hy.lift hY x e h hx,map_zero,sub_zero]
  intro x
  rw [map_sub,hb,Chain.square,sub_zero]

theorem exact_graph (hn : k < n) (E : Finset (Edge k)) : Exact n E := by
  induction hE : #E using Nat.strong_induction_on generalizing E with
  | ind m ih =>
    subst m
    rcases eq_empty_or_nonempty E with rfl|h
    · exact exact_empty hn
    obtain ⟨p,hp⟩ := h
    rw [← insert_erase hp]
    apply Exact.insert (ih _ (card_erase_lt_of_mem hp) _ rfl)
    have hlt : #(shrink p (E.erase p)) < #E := card_image_le.trans_lt (card_erase_lt_of_mem hp)
    exact ih _ hlt _ rfl

end Coherent.Pairs

end QGCT.Masking
