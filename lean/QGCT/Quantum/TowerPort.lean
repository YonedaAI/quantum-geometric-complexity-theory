module

public import QGCT.Quantum.TowerInvert

/-!
# A positive binary transmission after at most one inversion
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope QGCT.Quantum.Residual.Tower

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i : Fin n}
    {g h q : Fin C.size} {p w : Wire n C.size} {b : Bool}

open scoped Classical

variable {Y H : Finset (Fin C.size)}

variable {S : Finset (Fin n)} {e : ℕ}

variable {J : Finset (Fin C.size)}

def ahead (D : Frame C A π) (i : Fin n) := D.readers (.input i) \ D.binary

/-- Exactly one raw reader and at most one intermediate signed relay. -/
structure Port (D : Frame C A π) (k : ℕ) (i : Fin n) (g : Fin C.size) where
  wire : Wire n C.size
  bit : Bool
  partner : Wire n C.size
  active : i ∈ D.active
  cheap : D.expense (.input i) ≤ k
  binary : D.Pair g bit wire partner
  route : (wire = .input i ∧ D.readers (.input i) = {g}) ∨
    ∃ q, wire = .gate q ∧ D.readers (.input i) = {q} ∧
      (∃ c, D.form q = .pass (.lit (.input i) c)) ∧ D.exits q = {g} ∧
      D.expense (.gate q) ≤ k ∧ q ≠ D.out

def readyLabels (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :=
  D.singles k X Y \ (D.heavy k).biUnion D.inputs

lemma ready_card (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :
    (D.singles k X Y).card ≤ (D.readyLabels k X Y).card + 2*(D.heavy k).card := by
  refine card_le_card_sdiff_add_card.trans (Nat.add_le_add_left ?_ _)
  rw [mul_comm]
  exact Scope.Masking.Anchors.union_cost fun _ _ => D.input_card _

lemma Regular.port (a : D.Regular k P X Y) (hi : i ∈ D.readyLabels k X Y) :
    ∃ g, Nonempty (D.Port k i g) := by
  obtain ⟨hh,hn⟩ := mem_sdiff.mp hi
  obtain ⟨hs,ht⟩ := mem_filter.mp hh
  have hu := a.marker_one hs ht
  have hm : D.marker i ∈ D.readers (.input i) := by rw [hu];simp
  have hg := safe_reader hs hm
  rcases a.branch hg.clear.mass hm with he|⟨b,w,he⟩
  · obtain ⟨q,hq⟩ := a.exit hg.clear
    obtain ⟨b,w,hb⟩ := a.invert_next hs hm he hq
    have ht' : D.expense (.gate (D.marker i)) ≤ k := by
      by_contra! hf
      exact hn (mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨hg.live,
        lt_of_lt_of_le hf (Nat.le_add_right _ _)⟩,mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hm).2⟩⟩)
    exact ⟨q,⟨⟨_,_,_,active_selected hs,affordable hs,hb,Or.inr
      ⟨_,rfl,hu,⟨_,he⟩,a.invert_one hs hm he hq,ht',hg.clear.out⟩⟩⟩⟩
  exact ⟨_,⟨⟨_,_,_,active_selected hs,affordable hs,he,Or.inl ⟨rfl,hu⟩⟩⟩⟩

namespace Port

variable (a : D.Port k i g)

include a

lemma binary_mem : g ∈ D.binary := a.binary.binary

lemma near (hg : g ∈ H) : i ∈ D.near H := by
  have he := (mem_filter.mp a.binary.left).2
  rcases a.route with ⟨hw,_⟩|⟨q,hw,hr,_⟩
  · exact D.near_direct hg (hw ▸ he)
  have hq : q ∈ D.readers (.input i) := by rw [hr];simp
  exact D.near_gate hg (g:=q) (hw ▸ he) (mem_filter.mp hq).2

lemma ahead_one : (D.ahead i).card ≤ 1 := by
  refine (card_le_card sdiff_subset).trans ?_
  rcases a.route with ⟨_,e⟩|⟨_,_,e,_⟩ <;> simp [e]

lemma before (hh : h ∈ D.ahead i) :
    a.wire = .gate h ∧ (∃ c, D.form h = .pass (.lit (.input i) c)) ∧ D.exits h = {g} ∧
      D.expense (.gate h) ≤ k ∧ h ≠ D.out := by
  obtain ⟨hr,hn⟩ := mem_sdiff.mp hh
  rcases a.route with ⟨_,e⟩|⟨q,hw,e,he,hq⟩
  · exact (hn ((mem_singleton.mp (e ▸ hr)).symm ▸ a.binary_mem)).elim
  rw [e,mem_singleton] at hr
  subst h
  exact ⟨hw,he,hq⟩

lemma direct (hh : h ∈ D.readers (.input i)) (hn : h ∉ D.ahead i) : h = g := by
  rcases a.route with ⟨_,e⟩|⟨q,_,e,he,_⟩
  · exact mem_singleton.mp (e ▸ hh)
  rw [e,mem_singleton] at hh
  subst h
  apply False.elim
  exact hn (mem_sdiff.mpr ⟨by rw [e];simp,fun h => by
    have := D.mem_binary.mp h
    obtain ⟨_,he⟩ := he
    rw [he] at this
    contradiction⟩)

end Port

end QGCT.Quantum.Residual.Frame
