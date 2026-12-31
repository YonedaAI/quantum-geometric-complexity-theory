module

public import QGCT.Quantum.CompanionSurcharge

/-!
# A sole negation needs an exterior user
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {D : Frame C A (fun _ => True)} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

variable {τ r' l' : ℕ}

def sites (D : Frame C A (fun _ => True)) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) := (D.singles k X Y).image D.marker

def inverters (D : Frame C A (fun _ => True)) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) := D.sites k X Y \ D.binary

namespace Regular

variable (a : D.Regular k P X Y)

include a

lemma singled (hi : i ∈ D.singles k X Y) :
    D.readers (.input i) = {D.marker i} :=
  a.marker_one (mem_filter.mp hi).1 (mem_filter.mp hi).2

lemma marker_read (hi : i ∈ D.singles k X Y) : D.marker i ∈ D.readers (.input i) := by
  rw [a.singled hi]
  simp

lemma marker_safe (hi : i ∈ D.singles k X Y) : D.Safe Y 5 (D.marker i) :=
  safe_reader (mem_filter.mp hi).1 (a.marker_read hi)

lemma sites_count : (D.sites k X Y).card = (D.singles k X Y).card := by
  apply card_image_of_injOn
  intro i hi j hj he
  exact a.private_one (mem_filter.mp hi).1 (a.singled hi)
    (active_selected (mem_filter.mp hj).1) (he.symm ▸ a.marker_read hj)

lemma site_raw (hg : g ∈ D.sites k X Y) :
    ∃ i ∈ D.singles k X Y, g ∈ D.readers (.input i) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  exact ⟨i,hi,a.marker_read hi⟩

lemma site_info (hg : g ∈ D.sites k X Y) :
    g ∈ D.mass ∧ g ∈ D.rest k X Y ∧ g ≠ D.out := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  have hc := (a.marker_safe hi).clear
  obtain ⟨q,hq,hr⟩ := a.enters hi
  have hs : q ∈ D.readers (.input i) := mem_filter.mpr ⟨(mem_sdiff.mp hq).1,hr⟩
  rw [a.singled hi] at hs
  exact ⟨hc.mass,mem_singleton.mp hs ▸ hq,hc.out⟩

lemma negative (hg : g ∈ D.inverters k X Y) :
    ∃ i ∈ D.singles k X Y, D.readers (.input i) = {g} ∧
      D.form g = .pass (.lit (.input i) false) := by
  obtain ⟨hs,hb⟩ := mem_sdiff.mp hg
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  refine ⟨i,hi,a.singled hi,?_⟩
  exact (a.branch (a.marker_safe hi).clear.mass (a.marker_read hi)).resolve_right
    (fun h => by obtain ⟨_,_,he⟩ := h;exact hb he.binary)

end Regular

lemma Escapes.sites_out (a : D.Escapes k P X Y τ) :
    D.sites k X Y ⊆ D.exterior k X Y τ := by
  intro g hg
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
  obtain ⟨q,hq,hr⟩ := a.single hi
  have hs : q ∈ D.readers (.input i) :=
    mem_filter.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hq).1).1,hr⟩
  rw [a.singled hi] at hs
  exact mem_singleton.mp hs ▸ hq

/-- A sole NOT reader must itself have an exterior user, up to the
same expense exception. Reverse the orientation of the target flip. -/
lemma Regular.negative_out (a : D.Regular k P X Y)
    (hw : ∀ i U, D.Box k X Y i U → (k+1)^(τ+1) < U.card)
    (hg : g ∈ D.inverters k X Y) (hc : g ∉ D.heavy k) :
    ∃ q ∈ D.exterior k X Y τ, q ∈ D.exits g := by
  by_contra! h
  obtain ⟨i,hi,hr,hf⟩ := a.negative hg
  obtain ⟨_,hu,ho⟩ := a.site_info (mem_sdiff.mp hg).1
  have h₁ : D.weight g ≤ k := le_of_not_gt fun e =>
    hc (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,e⟩)
  have h₂ : (D.exits g).card ≤ k := (Nat.le_add_left _ _).trans h₁
  have e (q) (hq : q ∈ D.exits g) : q ∈ D.frontline k X Y ∪ D.chamber k X Y τ := by
    by_contra hn
    obtain ⟨hx,hy⟩ := notMem_union.mp hn
    exact h _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨live_exit hq,hx⟩,hy⟩) hq
  choose! F ht he hp using fun q hq => envelope (e q hq)
  let Q := (D.exits g).biUnion F
  have hQ : Q.card ≤ k*(k+1)^τ :=
    (Scope.Masking.Anchors.union_cost hp).trans (Nat.mul_le_mul_right _ h₂)
  have hb : D.Box k X Y i (insert g Q) := by
    refine ⟨(mem_filter.mp hi).1,by rw [hr];simp,?_,true,?_⟩
    · intro r hr' hn hr''
      rw [hr,mem_singleton] at hr''
      obtain ⟨q,hq,ht⟩ := mem_biUnion.mp ((mem_insert.mp hr').resolve_left hr'')
      obtain ⟨hu,hs⟩ := he q hq r ht hn
      exact ⟨hu,fun _ he => mem_insert_of_mem (mem_biUnion.mpr ⟨_,hq,hs he⟩)⟩
    intro r hr'
    rw [hr] at hr'
    obtain rfl := mem_singleton.mp hr'
    exact ⟨ho,h₁,fun q hq => mem_insert_of_mem (mem_biUnion.mpr ⟨_,hq,ht _ hq⟩),
      Or.inr ⟨rfl,hf⟩⟩
  have h₃ := hw _ _ hb
  rw [pow_succ',add_mul,one_mul] at h₃
  have := card_insert_le g Q
  have := pow_pos (show 0 < k+1 by omega) τ
  omega

end Frame
end QGCT.Quantum.Residual
