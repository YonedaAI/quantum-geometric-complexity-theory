module

public import QGCT.Gap.Seven
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite acyclic presentations of a Boolean output

The wire type is arbitrary. A net contains distinct wires. Each non-input vertex has two
different predecessors of strictly smaller rank. The relation `R` will
be either ordinary monotone gates or gates with arbitrary input and
output signs. Retaining an inclusion-minimal closed subfamily removes
unused gates without changing any surviving gate.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Finset

abbrev Bit := BooleanFunction 7
abbrev Vertices := Finset Bit
abbrev Rule := Bit → Bit → Bit → Prop

variable {α : Type} [DecidableEq α]

structure Net (I : Finset α) (R : α → α → α → Prop) where
  gates : Finset α
  args : α → Finset α
  rank : α → ℕ
  fresh : ∀ z ∈ gates, z ∉ I
  earlier : ∀ z ∈ gates, ∀ x ∈ args z, x ∈ I ∪ gates ∧ rank x < rank z
  valid : ∀ z ∈ gates, ∃ x y, x ≠ y ∧ args z = {x,y} ∧ R z x y

namespace Net

variable {I : Finset α} {R : α → α → α → Prop} {x y z r : α} (P : Net I R)

def all : Finset α := I ∪ P.gates

def empty (I : Finset α) (R : α → α → α → Prop) : Net I R where
  gates := ∅
  args _ := ∅
  rank _ := 0
  fresh := by simp
  earlier := by simp
  valid := by simp

theorem mem_all : x ∈ P.all ↔ x ∈ I ∨ x ∈ P.gates := mem_union

theorem inp (h : x ∈ I) : x ∈ P.all := mem_union_left _ h

theorem node (h : x ∈ P.gates) : x ∈ P.all := mem_union_right _ h

theorem source (hz : z ∈ P.gates) (hx : x ∈ P.args z) : x ∈ P.all :=
  (P.earlier _ hz _ hx).1

theorem lower (hz : z ∈ P.gates) (hx : x ∈ P.args z) : P.rank x < P.rank z :=
  (P.earlier _ hz _ hx).2

theorem add_node (hx : x ∈ P.all) (hy : y ∈ P.all) (hne : x ≠ y)
    (hz : z ∉ P.all) (hr : R z x y) :
    ∃ Q : Net I R, Q.all = insert z P.all ∧ Q.gates.card ≤ P.gates.card + 1 := by
  let A := Function.update P.args z {x,y}
  let d := Function.update P.rank z (max (P.rank x) (P.rank y) + 1)
  let G := insert z P.gates
  have he : I ∪ G = insert z P.all := by ext v; simp [G, all]
  have hd (v : α) (hv : v ∈ P.all) : d v = P.rank v :=
    Function.update_of_ne (show v ≠ z from fun h => hz (h ▸ hv)) _ _
  have h₁ : ∀ v ∈ G, v ∉ I := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact fun h => hz (P.inp h)
    exact P.fresh v hv
  have h₂ : ∀ v ∈ G, ∀ u ∈ A v, u ∈ I ∪ G ∧ d u < d v := by
    intro v hv u hu
    rw [he]
    rcases mem_insert.mp hv with rfl | hv
    · simp only [A, Function.update_self, mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact ⟨mem_insert_of_mem hx, by rw [hd _ hx]; simp [d]⟩
      · exact ⟨mem_insert_of_mem hy, by rw [hd _ hy]; simp [d]⟩
    · have hvz : v ≠ z := fun h => hz (h ▸ P.node hv)
      rw [show A v = P.args v from Function.update_of_ne hvz _ _] at hu
      exact ⟨mem_insert_of_mem (P.source hv hu), by
        rw [hd _ (P.source hv hu), hd _ (P.node hv)]
        exact P.lower hv hu⟩
  have h₃ : ∀ v ∈ G, ∃ a b, a ≠ b ∧ A v = {a,b} ∧ R v a b := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact ⟨x, y, hne, Function.update_self _ _ _, hr⟩
    have hvz : v ≠ z := fun h => hz (h ▸ P.node hv)
    rw [show A v = P.args v from Function.update_of_ne hvz _ _]
    exact P.valid _ hv
  exact ⟨⟨G,A,d,h₁,h₂,h₃⟩, he, card_insert_le _ _⟩

/-- Any available output admits a presentation with no dead gates. -/
structure Trimmed (r : α) : Prop where
  output : r ∈ P.all
  used : ∀ x ∈ P.gates, x ≠ r → ∃ z ∈ P.gates, x ∈ P.args z

theorem trim (hr : r ∈ P.all) :
    ∃ Q : Net I R, Q.Trimmed r ∧ Q.gates.card ≤ P.gates.card := by
  let ok (G : Finset α) := r ∈ I ∪ G ∧ ∀ z ∈ G, ∀ x ∈ P.args z, x ∈ I ∪ G
  let D := P.gates.powerset.filter ok
  have hm : P.gates ∈ D := mem_filter.mpr
    ⟨mem_powerset.mpr Finset.Subset.rfl, hr, fun _ hz _ hx => P.source hz hx⟩
  obtain ⟨G, hg, hl⟩ := D.exists_min_image Finset.card ⟨_, hm⟩
  obtain ⟨hs, ho, hu⟩ := mem_filter.mp hg
  have hs' := mem_powerset.mp hs
  let Q : Net I R := ⟨G, P.args, P.rank, fun _ h => P.fresh _ (hs' h),
    fun z h x hx => ⟨hu z h x hx, P.lower (hs' h) hx⟩, fun _ h => P.valid _ (hs' h)⟩
  refine ⟨Q, ⟨ho, fun x hx hn => ?_⟩, card_le_card hs'⟩
  change x ∈ G at hx
  change ∃ z ∈ G, x ∈ P.args z
  by_contra! h
  have keep (u : α) (hh : u ∈ I ∪ G) (he : u ≠ x) : u ∈ I ∪ G.erase x :=
    mem_union.mpr ((mem_union.mp hh).imp_right (fun hy => mem_erase.mpr ⟨he, hy⟩))
  have ht : G.erase x ∈ D := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs'),
      keep _ ho hn.symm, fun z hz y hy => ?_⟩
    have hz' := (mem_erase.mp hz).2
    exact keep _ (hu z hz' y hy) (fun he => h z hz' (he ▸ hy))
  exact (card_lt_card (erase_ssubset hx)).not_ge (hl _ ht)

theorem Trimmed.maximal {P : Net I R} (h : P.Trimmed r) (hx : x ∈ P.gates) :
    P.rank x ≤ P.rank r := by
  obtain ⟨z, hz, hm⟩ := P.gates.exists_max_image P.rank ⟨x, hx⟩
  have he : z = r := by
    by_contra hn
    obtain ⟨y, hy, hu⟩ := h.used _ hz hn
    exact (P.lower hy hu).not_ge (hm y hy)
  exact he ▸ hm x hx

end Net

end QGCT.Gap
