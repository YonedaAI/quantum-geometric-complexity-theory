module

public import QGCT.Quantum.RidgeBases

/-!
# A common polarity at the first merges determines one assignment
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {x z : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b c : Bool} {Y : Finset (Fin C.size)} {T : Finset (Fin n)}
    {U V : Finset (Fin C.size)} {r s : Fin C.size} {W : Finset (Fin C.size)}

open scoped Classical

variable {F : Finset (Fin C.size)}

namespace Fringe

variable (a : D.Fringe k P X Y T U V F)

include a

omit a in
def tint (D : Frame C A π) (U : Finset (Fin C.size)) (T : Finset (Fin n)) (b : Bool) :=
  T.filter fun i => ∃ g ∈ U, ∃ w, D.Pair g b (.input i) w

omit a in
def AtBase (D : Frame C A π) (V : Finset (Fin C.size)) (b : Bool) :=
  ∀ g ∈ V, (D.contacts V g).card = 0 → ∃ p w, D.Pair g (!b) p w

lemma has_tint (he : AtBase D V b) : (tint D U T b).Nonempty := by
  obtain ⟨q,hq,hc⟩ := a.starts
  obtain ⟨_,_,hp⟩ := he _ hq hc
  obtain ⟨c,i,j,g,r,h,s,hg,_,J⟩ := a.root hq hc
  have : c = b := by simpa using J.site.bit hp
  subst c
  refine ⟨i,mem_filter.mpr ⟨?_,g,hg,J.incoming⟩⟩
  rw [a.labels]
  exact origin (double_of_twins J.left J.first) hg J.first.first

lemma tinted (hg : g ∈ U) (he : q ∈ D.exits g) (hm : D.Pair q (!b) p w)
    (px : π x) (hx : Fixed x D.z (D.context g)) (ht : Fixed x (fun _ => b) (tint D U T b)) :
    sig C g x = b := by
  obtain ⟨i,hi,r,hr⟩ := front (a.direct hg)
  obtain ⟨c,v,hp⟩ := a.pair hi hr
  obtain ⟨_,he⟩ := a.successor hi hr hp he
  have : c = b := by simpa using he.bit hm
  subst c
  have hi' : i ∈ T := by
    rw [a.labels]
    exact origin (double_of_twins hi hr) hg hr.first
  have hb : traceAt C x (.input i) = b := ht i (mem_filter.mpr ⟨hi',g,hg,_,hp⟩)
  rw [hp.equation px hx,hb,merge_forces]

lemma assign_all (he : AtBase D V b) (px : π x)
    (hx : ∀ g ∈ U ∪ V, Fixed x D.z (D.context g))
    (ht : Fixed x (fun _ => b) (tint D U T b)) :
    ∀ g ∈ V, sig C g x = b := by
  intro g hg
  by_contra hn
  let W := V.filter fun v => sig C v x ≠ b
  obtain ⟨v,hv,hm⟩ := exists_min_image W id ⟨_,mem_filter.mpr ⟨hg,hn⟩⟩
  obtain ⟨hv,hne⟩ := mem_filter.mp hv
  have hh (q) (hq : q ∈ V) (he : v ∈ D.exits q) : sig C q x = b := by
    by_contra h'
    exact (exit_lt he).not_ge (hm _ (mem_filter.mpr ⟨hq,h'⟩))
  obtain ⟨q,hq,u,hu,_,c,hp⟩ := a.pair_at hv
  have hfx := hx _ (mem_union_right _ hv)
  apply hne
  by_cases hc : c = b
  · subst c
    have hr : (D.contacts V v).Nonempty := by
      by_contra h
      obtain ⟨_,_,h₁⟩ := he _ hv (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
      have := hp.bit h₁
      cases b <;> contradiction
    obtain ⟨r,hr⟩ := hr
    have hr' : v ∈ D.exits r :=
      mem_filter.mpr ⟨(mem_sdiff.mp (a.middle hv)).1,(mem_filter.mp hr).2⟩
    have hf : traceAt C x (.gate r) = b := hh _ (mem_filter.mp hr).1 hr'
    have h := feeds hr'
    rw [hp.deps] at h
    simp only [mem_insert,mem_singleton,Wire.gate.injEq] at h
    rcases h with rfl|rfl
    · rw [hp.equation px hfx,hf,merge_forces]
    rw [hp.swap.equation px hfx,hf,merge_forces]
  rw [Bool.eq_not_of_ne hc] at hp
  have hb (r) (hr : r ∈ U ∪ V) (he : v ∈ D.exits r) : traceAt C x (.gate r) = b := by
    rcases mem_union.mp hr with h|h
    · exact a.tinted h he hp px (hx _ (mem_union_left _ h)) ht
    exact hh _ h he
  rw [hp.equation px hfx,hb _ hq hp.left,hb _ hu hp.right,merge_both]

lemma paint (he : AtBase D V b) : D.Painted k P X Y (tint D U T b) T b U V F := by
  refine ⟨a,filter_subset _ _,a.has_tint he,?_⟩
  intro v hv
  refine ⟨(U ∪ V).biUnion D.context,?_,?_,?_⟩
  · intro i hi
    obtain ⟨g,_,hg⟩ := mem_biUnion.mp hi
    exact mem_sdiff.mpr ⟨a.aligned g hg,disjoint_left.mp (D.free _) hg⟩
  · have h₁ : (U ∪ V).card ≤ 9 := (card_union_le _ _).trans (by rw [a.five,a.four])
    exact (Scope.Masking.Anchors.union_cost fun _ _ => a.bound _).trans
      ((Nat.mul_le_mul_right P h₁).trans (by omega))
  exact fun _ px hx ht => a.assign_all he px
    (fun g hg _ h => hx _ (mem_biUnion.mpr ⟨_,hg,h⟩)) ht _ hv

end Fringe

end QGCT.Quantum.Residual.Frame
