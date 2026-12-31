module

public import QGCT.Quantum.OutletBox

/-!
# At least one reading of each inexpensive double must escape
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

variable {τ r' l' : ℕ}

def exterior (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (τ : ℕ) := D.rest k X Y \ D.chamber k X Y τ

def leaving (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (τ : ℕ) :=
  (D.frontline k X Y).filter fun g => ∃ q ∈ D.exterior k X Y τ, q ∈ D.exits g

def caution (D : Frame C A π) (k : ℕ) := (D.heavy k).biUnion D.inputs

lemma caution_card (D : Frame C A π) (k : ℕ) :
    (D.caution k).card ≤ 2*(D.heavy k).card := by
  rw [mul_comm]
  exact Scope.Masking.Anchors.union_cost fun g _ => D.input_card g

def span (k τ : ℕ) := 2*(k+1)^τ+2

structure Escapes (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (τ : ℕ) : Prop extends D.Regular k P X Y where
  wide : ∀ i U, D.Box k X Y i U → span k τ < U.card

namespace Escapes

variable (a : D.Escapes k P X Y τ)

include a

lemma single (hi : i ∈ D.singles k X Y) :
    ∃ g ∈ D.exterior k X Y τ, Wire.input i ∈ (D.form g).deps := by
  obtain ⟨g,hg,he⟩ := a.enters hi
  have hh : g ∈ D.readers (.input i) := mem_filter.mpr ⟨(mem_sdiff.mp hg).1,he⟩
  have hr : D.readers (.input i) = {g} :=
    Subset.antisymm (fun _ h => mem_singleton.mpr
      (card_le_one.mp (mem_filter.mp hi).2 _ h _ hh)) (singleton_subset_iff.mpr hh)
  refine ⟨g,mem_sdiff.mpr ⟨hg,?_⟩,he⟩
  intro hc
  obtain ⟨U,hu,hs,hc'⟩ := envelope (mem_union_right _ hc)
  have hB : D.Box k X Y i U :=
    ⟨(mem_filter.mp hi).1,by rw [hr];simp [hu],fun q h e _ => hs q h e,false,fun q hq => by
      rw [hr] at hq
      obtain rfl := mem_singleton.mp hq
      obtain ⟨hp,hv⟩ := hs _ hu (mem_sdiff.mp hg).2
      exact ⟨hp.2.1,hp.2.2,hv,Or.inl ⟨hp.1,rfl⟩⟩⟩
  have := a.wide _ _ hB
  unfold span at this
  omega

lemma trapped (hi : i ∈ D.doubles k X Y) (hn : i ∉ D.caution k)
    (hg : g ∈ D.readers (.input i)) (he : g ∉ D.leaving k X Y τ) :
    D.localGate k g ∧ ∃ U, D.Contains k X Y U ∧ D.exits g ⊆ U ∧ U.card ≤ (k+1)^τ := by
  have hf : g ∈ D.frontline k X Y := mem_biUnion.mpr ⟨_,hi,hg⟩
  have hu := (mem_sdiff.mp hi).1
  have hs := safe_reader hu hg
  obtain ⟨r,ht⟩ := twins_of_double hi hg
  obtain ⟨b,w,hp⟩ := a.pair hu ht
  have hl : D.weight g ≤ k := by
    by_contra! h
    exact hn (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hs.live,h⟩,
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hg).2⟩⟩)
  obtain ⟨q,hq⟩ := a.exit hs.clear
  have hr := a.only_exit hu ht hq
  have hc : q ∈ D.chamber k X Y τ := by
    by_contra e
    exact he (mem_filter.mpr ⟨hf,q,mem_sdiff.mpr ⟨a.outside (live_exit hq) hr,e⟩,hq⟩)
  obtain ⟨U,hU,hs',hc'⟩ := envelope (mem_union_right _ hc)
  exact ⟨⟨hp.binary,hs.clear.out,hl⟩,U,hs',by rw [hr];simp [hU],hc'⟩

theorem exits_double (hi : i ∈ D.doubles k X Y) (hn : i ∉ D.caution k) :
    ∃ g ∈ D.leaving k X Y τ, g ∈ D.readers (.input i) := by
  by_contra! h
  obtain ⟨g,hg⟩ := a.receives (mem_sdiff.mp hi).1
  obtain ⟨r,ht⟩ := twins_of_double hi hg
  obtain ⟨hg',U,hU,hgU,hc⟩ := a.trapped hi hn hg (fun e => h _ e hg)
  obtain ⟨hr',V,hV,hrV,hd⟩ := a.trapped hi hn ht.second (fun e => h _ e ht.second)
  have hh := a.twins (mem_sdiff.mp hi).1 ht
  let S := D.readers (.input i)
  have hS : S ⊆ D.frontline k X Y := fun _ h => mem_biUnion.mpr ⟨_,hi,h⟩
  have hF : D.Contains k X Y (S ∪ (U ∪ V)) := by
    intro q hq he
    rcases mem_union.mp ((mem_union.mp hq).resolve_left (fun hu => he (hS hu))) with e|e
    · exact ⟨(hU _ e he).1,(hU _ e he).2.trans (subset_union_left.trans subset_union_right)⟩
    exact ⟨(hV _ e he).1,(hV _ e he).2.trans (subset_union_right.trans subset_union_right)⟩
  have hbox : D.Box k X Y i (S ∪ (U ∪ V)) := by
    refine ⟨(mem_sdiff.mp hi).1,subset_union_left,fun q h e _ => hF q h e,false,?_⟩
    intro q hq
    rw [hh] at hq
    rcases mem_insert.mp hq with rfl|e
    · exact ⟨hg'.2.1,hg'.2.2,hgU.trans (subset_union_left.trans subset_union_right),Or.inl ⟨hg'.1,rfl⟩⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨hr'.2.1,hr'.2.2,hrV.trans (subset_union_right.trans subset_union_right),Or.inl ⟨hr'.1,rfl⟩⟩
  have h₁ := a.wide _ _ hbox
  have h₂ := card_union_le S (U ∪ V)
  have h₃ := card_union_le U V
  have h₄ : S.card ≤ 2 := by unfold S;rw [hh];exact card_le_two
  unfold span at h₁
  omega

theorem leaves : (D.doubles k X Y).card ≤
    (D.leaving k X Y τ).card + 2*(D.heavy k).card := by
  let T := D.doubles k X Y \ D.caution k
  have h (i) (hi : i ∈ T) := a.exits_double (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! g hg hr using h
  have hd : T.card ≤ (D.leaving k X Y τ).card := by
    apply card_le_card_of_injOn g hg
    intro i hi j hj he
    have hi' := (mem_sdiff.mp hi).1
    have hj' := (mem_sdiff.mp hj).1
    obtain ⟨_,r⟩ := twins_of_double hi' (hr _ hi)
    obtain ⟨_,s⟩ := twins_of_double hj' (hr _ hj)
    exact a.unique a.test (mem_sdiff.mp hi').1 (mem_sdiff.mp hj').1 r (he.symm ▸ s)
  have := le_card_sdiff (D.caution k) (D.doubles k X Y)
  have := D.caution_card k
  unfold T at hd
  omega

end Escapes

end Frame
end QGCT.Quantum.Residual
