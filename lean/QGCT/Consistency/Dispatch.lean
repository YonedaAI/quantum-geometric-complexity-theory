module

public import QGCT.Consistency.Residual

/-!
# Either three gates disappear or two gates carry the same primary

The two sets of consumers of an input and its first reader's
output are disjoint in a minimal representation. Unless their
union contains three nodes, both sets are singletons and both
readers transport the input with fixed signs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Pruning

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset
open QGCT.Gap.Slices.Full

variable {n m k r : ℕ} {i j : Fin n} {s b : Bool} {A B : Finset (Fin n)}
  {u v f : Bit n} {x y : BitString n} {D : Finset (Node n)} {g h : Node n}


def Rich (f : Bit n) (A : Finset (Fin n)) :=
  ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Free f i j

theorem Rich.pairs (h : Rich f A) : Pairs f A :=
  fun i hi j hj hn => (h i hi j hj hn).cross

theorem Free.no_source (h : Free f i j) (hn : i ≠ j) : f ≠ primary i := by
  rintro rfl
  obtain ⟨x,_,⟨y,hy,he⟩,_⟩ := h false false
  exact he (hy.2 i hn)

theorem Free.no_reader (h : Free f i j) (hn : i ≠ j) (hg : primary i ∈ g.args) :
    f ≠ g.out := by
  rintro rfl
  rcases describe hg with rfl|⟨a,v,hv⟩
  · obtain ⟨x,_,⟨y,hy,he⟩,_⟩ := h false false
    exact he (congrArg Bool.not (hy.2 i hn))
  obtain ⟨x,_,⟨y,hy,he⟩,hx,_⟩ := h a false
  have hy' := (hy.2 i hn).symm.trans hx
  exact he (by simp [hv.2,join,primary,hx,hy'])

def crowd (D : Finset (Node n)) (i : Fin n) (g : Node n) :=
  reads D (primary i) ∪ reads D g.out

structure Triple (D : Finset (Node n)) (i : Fin n) (T : Finset (Node n)) : Prop where
  size : T.card = 3
  cover : ∃ g ∈ D, primary i ∈ g.args ∧ T ⊆ crowd D i g

structure Deep (D : Finset (Node n)) (f : Bit n) (i : Fin n) (g h : Node n) : Prop where
  first : g ∈ D
  second : h ∈ D
  follows : g.out ∈ h.args
  sign : Signed f i g.out
  sign' : Signed f i h.out

theorem classify (hD : Essential (basis n) D f) (hp : Rich f A)
    (hs : 2 ≤ A.card) (hi : i ∈ A) :
    (∃ T, Triple D i T) ∨ ∃ g h, Deep D f i g h := by
  obtain ⟨j,hj,hij⟩ := exists_mem_ne hs i
  have hf := hp i hi j hj hij.symm
  have he := hf.no_source hij.symm
  have ha := hp.pairs.alive hs hi
  obtain ⟨g,hg⟩ := (origin _ _ _).exits hD.generates he ha
  obtain ⟨hg',hu⟩ := mem_filter.mp hg
  have hh := hf.no_reader hij.symm hu
  obtain ⟨b,hb,hw⟩ := hD.used hg' hh
  have hb' : b ∈ reads D g.out := mem_filter.mpr ⟨hb,hw⟩
  by_cases hC : 3 ≤ (crowd D i g).card
  · obtain ⟨T,ht,hc⟩ := exists_subset_card_eq hC
    exact Or.inl ⟨T,hc,g,hg',hu,ht⟩
  right
  have hd : Disjoint (reads D (primary i)) (reads D g.out) := by
    apply disjoint_left.mpr
    intro h hr hr'
    obtain ⟨hh,hv⟩ := mem_filter.mp hr
    exact hD.no_adjacent (mem_image_of_mem _ (mem_univ _)) hg' hh hu hv (mem_filter.mp hr').2
  rw [crowd,card_union_of_disjoint hd] at hC
  have := card_pos.mpr (show (reads D (primary i)).Nonempty from ⟨g,hg⟩)
  have := card_pos.mpr (show (reads D g.out).Nonempty from ⟨b,hb'⟩)
  have h₁ : reads D (primary i) = {g} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hg) (by rw [card_singleton]; omega)).symm
  have h₂ : reads D g.out = {b} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hb') (by rw [card_singleton]; omega)).symm
  have h₃ := ((origin _ _ _).advance hD.generates he ha h₁).1
  exact ⟨g,b,hg',hb,hw,h₃.signed,(h₃.advance hD.generates hh ha h₂).1.signed⟩

end QGCT.Consistency.Pruning
