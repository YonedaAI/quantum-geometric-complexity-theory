module

public import QGCT.Quantum.IndexSelectors

/-!
# A query changing only two coordinates

Disable bⱼ → cⱼ and enable uᵢ → vᵢ. Every other auxiliary site
wₖ is occupied. Consequently bⱼ → wᵢ → sᵢ is forced, and every
other bₖ → cₖ is forced. The only remaining destination for i is j.
This argument uses injectivity alone, so it holds for every cycle cover.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib QGCT.BooleanSemantics
open scoped Classical

namespace QGCT.Quantum.Access.Selectors

variable {m : ℕ} {X : Finset (Fin m)} {L : Finset (Fin (m*m))}
  (A : Selectors X L) {σ : Perm (Fin m)}

def Extra (e : Fin (m*m)) : Prop :=
  (∃ k l, e = edge (A.b k) (A.w l)) ∨ (∃ k, e = edge (A.r k) (A.c k)) ∨
    (∃ k, e = edge (A.w k) (A.s k))

def graph (σ : Perm (Fin m)) (x : BitString (m*m)) (i j : ↥X) (e : Fin (m*m)) : Bool :=
  if e = edge (A.b j) (A.c j) then false else
    if e = edge (A.u i) (A.v i) ∨ A.Extra e then true else Routes.background X σ x e

lemma fixed (x : BitString (m*m)) (i j : ↥X) {p q : Fin m} (hp : p ∈ X) (hq : q ∈ X) :
    A.graph σ x i j (edge p q) = x (edge p q) := by
  have hb (k) : p ≠ A.b k := fun h => A.bx k (h ▸ hp)
  have hr (k) : p ≠ A.r k := fun h => A.rx k (h ▸ hp)
  have hu (k) : p ≠ A.u k := fun h => A.ux k (h ▸ hp)
  have hw (k) : p ≠ A.w k := fun h => A.wx k (h ▸ hp)
  simp only [graph,Extra,edge_eq,hb,hr,hu,hw,false_and,or_self,exists_false,ite_false,
    Routes.background,edge,Equiv.symm_apply_apply,hp,hq,and_self,ite_true]

lemma address (x : BitString (m*m)) (i j i' j' : ↥X) {e : Fin (m*m)} (he : e ∉ L) :
    A.graph σ x i j e = A.graph σ x i' j' e := by
  have hb (k) : e ≠ edge (A.b k) (A.c k) := fun h => he (h.symm ▸ A.arc (true,A.site k))
  have hu (k) : e ≠ edge (A.u k) (A.v k) := fun h => he (h.symm ▸ A.arc (false,A.aux k))
  simp only [graph,hb,hu,ite_false,false_or]

lemma data {x y : BitString (m*m)} (i j : ↥X) {e : Fin (m*m)} (h : x e = y e) :
    A.graph σ x i j e = A.graph σ y i j e := by
  simp only [graph,Routes.background,h]

private lemma row {x : BitString (m*m)} {i j : ↥X} {p q : Fin m}
    (he : A.graph σ x i j (edge p q) = true) :
    (p = A.b j → q ≠ A.c j) ∧
    (σ p = q ∨ (p ∈ X ∧ q ∈ X) ∨ (p = A.u i ∧ q = A.v i) ∨
      (∃ k l, p = A.b k ∧ q = A.w l) ∨ (∃ k, p = A.r k ∧ q = A.c k) ∨
      (∃ k, p = A.w k ∧ q = A.s k)) := by
  simp only [graph,Extra,edge_eq] at he
  split at he
  · contradiction
  rename_i h
  refine ⟨fun hp hq => h ⟨hp,hq⟩,?_⟩
  split at he
  · exact Or.inr (Or.inr ‹_›)
  simp only [Routes.background,edge,Equiv.symm_apply_apply] at he
  split at he
  · exact Or.inr (Or.inl ‹_›)
  exact Or.inl (of_decide_eq_true he)

theorem forced (h : A.R.Segments σ) (x : BitString (m*m)) (i j : ↥X)
    {ρ : Perm (Fin m)} (he : ∀ p, A.graph σ x i j (edge p (ρ p)) = true) :
    ρ i.val = j.val := by
  have hu (k : ↥X) : ρ (A.u k) = A.w k ∨ (k = i ∧ ρ (A.u k) = A.v i) := by
    rcases (A.row (he (A.u k))).2 with
      e | ⟨hx,_⟩ | ⟨eq,hv⟩ | ⟨l,_,eq,_⟩ | ⟨l,eq,_⟩ | ⟨l,eq,_⟩
    · exact Or.inl (e.symm.trans (A.path_aux h k).1)
    · exact (A.ux k hx).elim
    · exact Or.inr ⟨A.u_inj eq,hv⟩
    · exact (A.ub k l eq).elim
    · exact (A.ru l k eq.symm).elim
    · exact (A.wu l k eq.symm).elim
  have hb (k : ↥X) : ρ (A.b k) = A.c k ∨ ρ (A.b k) = A.w i := by
    rcases (A.row (he (A.b k))).2 with
      e | ⟨hx,_⟩ | ⟨eq,_⟩ | ⟨_,l,_,ew⟩ | ⟨l,eq,_⟩ | ⟨l,eq,_⟩
    · exact Or.inl (e.symm.trans (A.path h k).2.2.2)
    · exact (A.bx k hx).elim
    · exact (A.ub i k eq.symm).elim
    · rcases hu l with e | ⟨rfl,_⟩
      · exact (A.ub l k (ρ.injective (e.trans ew.symm))).elim
      · exact Or.inr ew
    · exact (A.rb l k eq.symm).elim
    · exact (A.wb l k eq.symm).elim
  have hbj := (hb j).resolve_left ((A.row (he (A.b j))).1 rfl)
  have hui := ((hu i).resolve_left
    (fun h => A.ub i j (ρ.injective (h.trans hbj.symm)))).2
  have hwi : ρ (A.w i) = A.s i := by
    rcases (A.row (he (A.w i))).2 with
      e | ⟨hx,_⟩ | ⟨eq,_⟩ | ⟨l,_,eq,_⟩ | ⟨l,eq,_⟩ | ⟨l,eq,hs⟩
    · exact (A.wu i i (ρ.injective
        (e.symm.trans ((A.path_aux h i).2.trans hui.symm)))).elim
    · exact (A.wx i hx).elim
    · exact (A.wu i i eq).elim
    · exact (A.wb i l eq).elim
    · exact (A.wr i l eq).elim
    · exact hs.trans (congrArg A.s (A.w_inj eq).symm)
  have hy : ρ i.val ∈ X := by
    rcases (A.row (he i.val)).2 with
      e | ⟨_,hy⟩ | ⟨eq,_⟩ | ⟨l,_,eq,_⟩ | ⟨l,eq,_⟩ | ⟨l,eq,_⟩
    · exact (A.xw i i (ρ.injective
        (e.symm.trans ((A.path h i).2.1.trans hwi.symm)))).elim
    · exact hy
    · exact (A.xu i i eq).elim
    · exact (A.xb i l eq).elim
    · exact (A.xr i l eq).elim
    · exact (A.xw i l eq).elim
  let y : ↥X := ⟨ρ i.val,hy⟩
  by_contra hn
  have hyj : y ≠ j := fun h => hn (congrArg Subtype.val h)
  have hby := (hb y).resolve_right (fun h => hyj (A.b_inj (ρ.injective (h.trans hbj.symm))))
  rcases (A.row (he (A.r y))).2 with
    e | ⟨hx,_⟩ | ⟨eq,_⟩ | ⟨l,_,eq,_⟩ | ⟨l,eq,hc⟩ | ⟨l,eq,_⟩
  · exact A.xr i y (ρ.injective (((A.path h y).1).symm.trans e))
  · exact A.rx y hx
  · exact A.ru y i eq
  · exact A.rb y l eq
  · have h' := A.r_inj eq
    subst l
    exact A.rb y y (ρ.injective (hc.trans hby.symm))
  · exact A.wr l y eq.symm

end QGCT.Quantum.Access.Selectors
