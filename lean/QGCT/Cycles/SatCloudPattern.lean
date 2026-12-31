module

public import QGCT.Cycles.SatCloudSaving

/-!
# Products of independent pair choices inside nested frames

The pattern records a distinguished word and a support condition.
It applies after arbitrary iterated embeddings by raw pair tags.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

namespace Census

namespace Interpolate
variable {x y u v : Word} {a s j : ℕ} {g h : Word → Bool}

variable {P Q R : Word → Prop}

def Pattern (x : Word) (d : ℕ) (P : Word → Prop) :=
  ∀ F : Word → Word, Function.Injective F →
    (∀ x y, F (x ++ y) = F x ++ F y) →
    (∀ x y : Word, y.length = x.length → (F y).length = (F x).length) →
    ∃ g : Word → Bool, Save (F x).length d g ∧ g (F x) = 1 ∧
      ∀ y : Word, y.length = (F x).length → g y = 1 →
        ∃ z : Word, z.length = x.length ∧ y = F z ∧ P z

theorem Pattern.realize (h : Pattern x d P) :
    ∃ g : Word → Bool, Save x.length d g ∧ g x = 1 ∧
      ∀ y : Word, y.length = x.length → g y = 1 → P y := by
  obtain ⟨g,hg,hx,hy⟩ := h id Function.injective_id (fun _ _ => rfl) (fun _ _ h => h)
  refine ⟨g,hg,hx,fun y hl he => ?_⟩
  obtain ⟨z,_,rfl,hz⟩ := hy y hl he
  exact hz

theorem fixed (x : Word) : Pattern x 0 (fun y => y=x) := by
  intro F _ _ _
  refine ⟨point (F x),save_any ..,decide_eq_true rfl,fun y _ h => ⟨x,rfl,?_,rfl⟩⟩
  exact of_decide_eq_true h

theorem pair (he : y.length = x.length) (hn : y ≠ x) :
    Pattern x 1 (fun z => z=x ∨ z=y) := by
  intro F hi _ hl
  refine ⟨_,pair_save (F x) (F y) (hl _ _ he),?_,fun u _ h => ?_⟩
  · rw [point,point,decide_eq_true rfl,decide_eq_false (hi.ne hn.symm)]
    rfl
  by_cases hx : u = F x
  · exact ⟨x,rfl,hx,Or.inl rfl⟩
  by_cases hy : u = F y
  · exact ⟨y,he,hy,Or.inr rfl⟩
  rw [point,point,decide_eq_false hx,decide_eq_false hy] at h
  exact Bool.false_ne_true h |>.elim

theorem Pattern.map (h : Pattern x d P) (he : ∀ y : Word, y.length = x.length → P y → Q y) :
    Pattern x d Q := by
  intro F hi ha hl
  obtain ⟨g,hg,hx,hy⟩ := h F hi ha hl
  refine ⟨_,hg,hx,fun y hy' he' => ?_⟩
  obtain ⟨z,hz,rfl,hp⟩ := hy y hy' he'
  exact ⟨z,hz,rfl,he z hz hp⟩

theorem Pattern.append (h : Pattern x d P) (h' : Pattern y s Q)
    (hc : ∀ u v : Word, u.length = x.length → v.length = y.length → P u → Q v → R (u ++ v)) :
    Pattern (x ++ y) (d+s) R := by
  intro F hi ha hl
  obtain ⟨g,hg,hx,hu⟩ := h F hi ha hl
  obtain ⟨g',hg',hy,hv⟩ := h' F hi ha hl
  rw [ha,List.length_append]
  refine ⟨_,hg.block hg',by rw [block_eval,hx,hy,one_mul],fun z hz he => ?_⟩
  have he' : g (z.take (F x).length) = 1 ∧ g' (z.drop (F x).length) = 1 := by
    change (g (z.take (F x).length) && g' (z.drop (F x).length)) = true at he
    rw [Bool.and_eq_true] at he
    exact he
  obtain ⟨u,hu',hu'',hp⟩ := hu _ (by simp [hz]) he'.1
  obtain ⟨v,hv',hv'',hq⟩ := hv _ (by simp [hz]) he'.2
  refine ⟨u ++ v,by simp [hu',hv'],?_,hc u v hu' hv' hp hq⟩
  rw [ha,← hu'',← hv'',List.take_append_drop]

theorem Pattern.tag (h : Pattern x d P) :
    Pattern (QGCT.First.tag x) d
      (fun v => ∃ u : Word, u.length = x.length ∧ v = QGCT.First.tag u ∧ P u) := by
  let T := QGCT.First.tag
  have ht : Function.Injective T :=
    Function.LeftInverse.injective (g := undelimit) QGCT.First.unpack
  have ha (x y : Word) : T (x ++ y) = T x ++ T y := by simp [T,QGCT.First.tag]
  have hl (x y : Word) (hh : y.length = x.length) : (T y).length = (T x).length := by
    unfold T
    rw [tag_length,tag_length,hh]
  intro F hi hf hp
  obtain ⟨g,hg,hx,hy⟩ := h (F ∘ T) (hi.comp ht)
    (fun x y => by simp only [Function.comp_apply,ha,hf]) (fun x y he => hp _ _ (hl _ _ he))
  refine ⟨_,hg,hx,fun v hv he => ?_⟩
  obtain ⟨z,hz,rfl,hp'⟩ := hy v hv he
  exact ⟨T z,hl _ _ hz,rfl,z,hz,rfl,hp'⟩


end Interpolate

end Census

end Suffix

end CloudGeometry

end QGCT.Cycles
