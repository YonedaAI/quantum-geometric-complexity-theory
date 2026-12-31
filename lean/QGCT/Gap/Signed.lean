module

public import QGCT.Gap.Degree

/-!
# Signed binary gates and robust dependence

Free signs on the two incoming wires and on the output of an AND gate
include AND, OR and all their signed variants. Fixing either operand to
its controlling value makes the gate constant. In a robust function,
all other inputs remain essential after any one input has been fixed.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap

open scoped Classical
open Cslib Finset

abbrev Row := BitString 7

def signed : Rule := fun h f g =>
  ∃ a b c : Bool, ∀ s, h s = (((f s ^^ a) && (g s ^^ b)) ^^ c)

def positiveGate : Rule := fun h f g => h = meetBit f g ∨ h = joinBit f g

def Changes (s t : Row) (h : Bit) := h s ≠ h t

def Witness (I : Vertices) (r v : Bit) (s t : Row) : Prop :=
  Changes s t r ∧ ∀ w ∈ I, Changes s t w → w = v

def Essential (I : Vertices) (r : Bit) : Prop :=
  ∀ v ∈ I, ∃ s t, Witness I r v s t

def Robust (I : Vertices) (r : Bit) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ∀ b : Bool, ∃ s t, Witness I r u s t ∧ v s = b ∧ v t = b

variable {I : Vertices} {P : Net I signed} {u v x y z r : Bit}

theorem positive_signed (h : positiveGate z x y) : signed z x y := by
  rcases h with rfl | rfl
  · exact ⟨false, false, false, fun s => by simp [meetBit]⟩
  · exact ⟨true, true, true, fun s => by
      unfold joinBit
      cases x s <;> cases y s <;> rfl⟩

theorem signed_swap (h : signed z x y) : signed z y x := by
  obtain ⟨a,b,c,he⟩ := h
  exact ⟨b,a,c,fun s => by rw [he, Bool.and_comm]⟩

theorem signed_blocker (h : signed z x y) :
    ∃ b : Bool, ∀ s t, y s = b → y t = b → z s = z t := by
  obtain ⟨a,b,c,he⟩ := h
  exact ⟨b, fun s t hs ht => by simp [he, hs, ht]⟩

theorem Net.signed_args (hz : z ∈ P.gates) (hx : x ∈ P.args z) :
    ∃ y, x ≠ y ∧ P.args z = {x,y} ∧ signed z x y := by
  obtain ⟨a,b,hne,he,hr⟩ := P.valid z hz
  rw [he, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨_, hne, he, hr⟩
  · exact ⟨_, hne.symm, he.trans (by ext; simp [or_comm]), signed_swap hr⟩

theorem Witness.origin {s t : Row} (h : Witness I r v s t) (P : Net I signed) :
    P.Origin v (Changes s t) := by
  refine ⟨h.2, fun z hz hu => ?_⟩
  obtain ⟨x,y,_,he,a,b,c,hr⟩ := P.valid z hz
  by_cases hx : x s = x t
  · refine ⟨y, by simp [he], ?_⟩
    exact fun hy => hu (by rw [hr,hr,hx,hy])
  exact ⟨x, by simp [he], hx⟩

theorem Net.Origin.used {R : Rule} {P : Net I R} {A : Bit → Prop} (h : P.Origin v A)
    (hr : r ∈ P.gates) (ha : A r) : ∃ z ∈ P.gates, v ∈ P.args z := by
  let D := P.gates.filter A
  obtain ⟨z, hz, hl⟩ := D.exists_min_image P.rank ⟨r, mem_filter.mpr ⟨hr, ha⟩⟩
  obtain ⟨hg, ht⟩ := mem_filter.mp hz
  obtain ⟨x, hx, hu⟩ := h.gate z hg ht
  rcases P.mem_all.mp (P.source hg hx) with hi | hi
  · exact ⟨z,hg,(h.input _ hi hu) ▸ hx⟩
  exact False.elim ((P.lower hg hx).not_ge (hl x (mem_filter.mpr ⟨hi,hu⟩)))

theorem Essential.used (h : Essential I r) (ht : P.Trimmed r) (hr : r ∈ P.gates) :
    P.Used r := by
  refine ⟨ht, fun v hv => ?_⟩
  obtain ⟨s,t,he⟩ := h v hv
  exact (he.origin P).used hr he.1

/-- A signed gate directly consuming two primary inputs must read
inputs that are also consumed somewhere else. -/
theorem Robust.gate_input (h : Robust I r) (ht : P.Trimmed r)
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) (hz : z ∈ P.gates)
    (ha : P.args z = {u,v}) (hg : signed z u v) : u ∈ P.forks := by
  by_contra hn
  have he := Net.unique_of_not_fork
    (Net.mem_users.mpr ⟨hz, show u ∈ P.args z by simp [ha]⟩) hn
  obtain ⟨b,hb⟩ := signed_blocker hg
  obtain ⟨s,t,hh,hs,ht'⟩ := h u hu v hv hne b
  have hw := ((Net.Corridor.beginAt P hu).step he).root ht (hh.origin P) hh.1
  exact hw (hb s t hs ht')

/-- A minimum-rank gate supplies two distinct repeated inputs. -/
theorem Robust.two_forks (h : Robust I r) (ht : P.Trimmed r) (hr : r ∈ P.gates) :
    2 ≤ (I ∩ P.forks).card := by
  obtain ⟨z,hz,hl⟩ := P.gates.exists_min_image P.rank ⟨r,hr⟩
  obtain ⟨x,y,hne,ha,hg⟩ := P.valid z hz
  have hi (u : Bit) (hu : u ∈ P.args z) : u ∈ I :=
    (P.mem_all.mp (P.source hz hu)).resolve_right
      (fun hu' => (P.lower hz hu).not_ge (hl u hu'))
  have hx := hi x (by simp [ha])
  have hy := hi y (by simp [ha])
  exact one_lt_card.mpr ⟨x, mem_inter.mpr ⟨hx,h.gate_input ht hx hy hne hz ha hg⟩,
    y, mem_inter.mpr ⟨hy,h.gate_input ht hy hx hne.symm hz (by ext; simp [ha,or_comm])
      (signed_swap hg)⟩, hne⟩

end QGCT.Gap
