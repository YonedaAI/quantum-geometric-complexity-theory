module

public import QGCT.Gap.FullReaders

/-!
# Cuts in least gate closure

If two rows agree at primary inputs outside a chosen set of
wires, an observable difference beyond that set has a witness
among the first gates reading a member of the set.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I E : Finset (Bit n)} {D : Finset (Node n)} {g : Node n}
  {u v f : Bit n} {x y : BitString n}

theorem agree (hf : f ∈ Span I D) (he : f ∉ E)
    (hi : ∀ u ∈ I, u ∉ E → u x = u y)
    (hg : ∀ g ∈ D, g.out ∉ E → ∀ u ∈ g.args, u ∈ E → g.out x = g.out y) :
    f x = f y := by
  suffices f ∈ {v | v ∉ E → v x = v y} from this he
  apply hf
  constructor
  · intro v hv
    rcases hv with hu | ⟨b,rfl⟩
    · exact hi _ hu
    exact fun _ => rfl
  intro b hb hh
  change b.out ∉ E → b.out x = b.out y
  intro hn
  by_cases ht : ∃ u ∈ b.args, u ∈ E
  · obtain ⟨w,hw,hw'⟩ := ht
    exact hg b hb hn w hw hw'
  exact b.equal x y fun u hu => hh u hu (fun h => ht ⟨u,hu,h⟩)

theorem cut (hf : f ∈ Span I D) (he : f ∉ E)
    (hi : ∀ u ∈ I, u ∉ E → u x = u y) (hne : f x ≠ f y) :
    ∃ g ∈ D, g.out ∉ E ∧ g.out x ≠ g.out y ∧ ∃ u ∈ g.args, u ∈ E := by
  by_contra! hh
  apply hne
  apply agree hf he hi
  intro b hb hu w hw hw'
  exact by_contra fun ht => hh b hb hu ht w hw hw'

theorem Critical.reader_changes (c : Critical I D f) (hu : u ∈ I) (he : u x ≠ u y)
    (hh : ∀ w ∈ I, w ≠ u → w x = w y) :
    ∃ b ∈ D, u ∈ b.args ∧ b.out x ≠ b.out y := by
  obtain ⟨b,hb,_,hne,w,hw,hw'⟩ := cut (E := {u}) c.generates
    (by simpa using c.sensitive.ne_input c.independent c.size hu)
    (fun w hw hn => hh w hw (by simpa using hn)) (c.sensitive _ hu x y he hh)
  exact ⟨b,hb,(mem_singleton.mp hw') ▸ hw,hne⟩

/-- A prescribed pair of primary values can be imposed while
the other primary signals agree with an arbitrary reference row. -/
theorem Independent.set_pair (hi : Independent I) (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v)
    (a b : Bool) (z : BitString n) :
    ∃ x, u x = a ∧ v x = b ∧ ∀ w ∈ I, w ≠ u → w ≠ v → w x = w z := by
  obtain ⟨x,hx⟩ := hi (fun w => if w = u then a else if w = v then b else w z)
  exact ⟨x,by simpa using hx _ hu,by simpa [hne.symm] using hx _ hv,
    fun w hw h₁ h₂ => by simpa [h₁,h₂] using hx _ hw⟩

def Later (D : Finset (Node n)) (g : Node n) (u v : Bit n) :=
  D.filter fun b => b ≠ g ∧ (u ∈ b.args ∨ v ∈ b.args)

theorem later_comm (D : Finset (Node n)) (g : Node n) (u v : Bit n) :
    Later D g u v = Later D g v u := by
  simp [Later,or_comm]

theorem before_later (hf : f ∈ Span I (D \ Later D g u v)) (hne : f ≠ u) (hne' : f ≠ v)
    (hxy : ∀ w ∈ I, w ≠ u → w ≠ v → w x = w y)
    (he : g.out x = g.out y) : f x = f y := by
  apply agree (E := {u,v}) hf (by simp [hne,hne'])
  · intro w hw hh
    simp at hh
    exact hxy w hw hh.1 hh.2
  intro b hb _ w hw h
  obtain ⟨hb,hl⟩ := mem_sdiff.mp hb
  by_cases he' : b = g
  · rwa [he']
  apply (hl (mem_filter.mpr ⟨hb,he',?_⟩)).elim
  simp at h
  rcases h with rfl | rfl
  · exact Or.inl hw
  exact Or.inr hw

end QGCT.Gap.Slices.Full
