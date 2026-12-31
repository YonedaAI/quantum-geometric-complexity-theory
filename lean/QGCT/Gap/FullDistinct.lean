module

public import QGCT.Gap.FullCritical

/-!
# Distinct outputs, acyclicity and absorption

Every selected node is necessary in a minimal family. In
particular two direct readers of the same primary cannot read
one another, since Boolean absorption would make one redundant.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I : Finset (Bit n)} {D : Finset (Node n)} {g h : Node n}
  {u v w f : Bit n} {τ : BitString n → BitString n}

theorem join_absorb (s t : Bool) (u v : Bit n) :
    join s u (join t u v) = u ∨ join s u (join t u v) = join t u v := by
  by_cases he : s = t
  · subst t
    right
    funext x
    unfold join op
    split <;> rfl
  left
  funext x
  unfold join op
  cases s <;> cases t <;> cases u x <;> first | contradiction | rfl

theorem join_inv (s : Bool) (u : Bit n) : Fixed (join s u (inv u)) := by
  refine ⟨s,funext fun x => ?_⟩
  unfold join inv op
  cases s <;> cases u x <;> rfl

theorem Forced.pair (hu : Forced τ u) (hv : Forced τ v) (hne : u ≠ v)
    (hg : u ∈ g.args) (hg' : v ∈ g.args) : Forced τ g.out := by
  rcases describe hg with rfl | ⟨s,w,hp⟩
  · exact (hne (mem_singleton.mp hg').symm).elim
  rw [hp.1] at hg'
  have he : v = w := mem_singleton.mp ((mem_insert.mp hg').resolve_left hne.symm)
  subst w
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨op s a b,funext fun x => ?_⟩
  rw [hp.2]
  exact congrArg₂ (op s) (congrFun ha x) (congrFun hb x)

namespace Essential

variable (e : Essential I D f)
include e

theorem unseen (hg : g ∈ D) : g.out ∉ Span I (D.erase g) := by
  intro hu
  apply e.indispensable hg
  apply e.generates
  refine ⟨fun _ => start,?_⟩
  intro b hb ht
  by_cases hbg : b = g
  · rwa [hbg]
  exact step (mem_erase.mpr ⟨hbg,hb⟩) ht

theorem before (hg : g ∈ D) (hh : h ∈ D) (hne : g ≠ h) :
    (g.out ∈ Span I (D.erase h) ∧ ∀ u ∈ g.args, u ∈ Span I (D.erase h)) ∨
    (h.out ∈ Span I (D.erase g) ∧ ∀ u ∈ h.args, u ∈ Span I (D.erase g)) := by
  obtain ⟨b,hb,ht⟩ := e.first (show ({g,h} : Finset (Node n)).Nonempty by simp)
    (insert_subset_iff.mpr ⟨hg,singleton_subset_iff.mpr hh⟩)
  have hg' : D \ {g,h} ⊆ D.erase h := by
    intro u hu
    simp at hu ⊢
    tauto
  have hh' : D \ {g,h} ⊆ D.erase g := by
    intro u hu
    simp at hu ⊢
    tauto
  simp only [mem_insert,mem_singleton] at hb
  rcases hb with rfl | rfl
  · have hu := fun u h => span_mono hg' (ht u h)
    exact Or.inl ⟨step (mem_erase.mpr ⟨hne,hg⟩) hu,hu⟩
  have hu := fun u h => span_mono hh' (ht u h)
  exact Or.inr ⟨step (mem_erase.mpr ⟨hne.symm,hh⟩) hu,hu⟩

theorem distinct (hg : g ∈ D) (hh : h ∈ D) (hne : g ≠ h) : g.out ≠ h.out := by
  intro he
  rcases e.before hg hh hne with h₁ | h₂
  · exact e.unseen hh (he ▸ h₁.1)
  exact e.unseen hg (he.symm ▸ h₂.1)

theorem acyclic (hg : g ∈ D) (hh : h ∈ D) (hu : g.out ∈ h.args) : h.out ∉ g.args := by
  intro hv
  have he : g ≠ h := by rintro rfl; exact e.new hg hu
  rcases e.before hg hh he with h₁ | h₂
  · exact e.unseen hh (h₁.2 _ hv)
  exact e.unseen hg (h₂.2 _ hu)

theorem no_adjacent (hp : u ∈ I) (hg : g ∈ D) (hh : h ∈ D)
    (hu : u ∈ g.args) (hv : u ∈ h.args) : g.out ∉ h.args := by
  intro ha
  have hne : g.out ≠ u := fun he => e.fresh hg (Or.inl (he.symm ▸ hp))
  rcases describe hv with rfl | ⟨s,w,hw⟩
  · exact hne (mem_singleton.mp ha)
  have he : g.out = w := by
    rw [hw.1] at ha
    exact mem_singleton.mp ((mem_insert.mp ha).resolve_left hne)
  have eq : h.out = join s u g.out := hw.2.trans (by rw [he])
  rcases describe hu with rfl | ⟨t,z,hz⟩
  · exact e.fresh hh (Or.inr (by rw [eq]; exact join_inv s u))
  rcases join_absorb s t u z with h₁ | h₂
  · exact e.new hh (by rw [eq,hz.2,h₁]; exact hv)
  exact e.new hh (by rw [eq,hz.2,h₂,← hz.2]; exact ha)

end Essential

end QGCT.Gap.Slices.Full
