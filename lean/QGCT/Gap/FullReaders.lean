module

public import QGCT.Gap.FullDistinct

/-!
# Rigidity of direct readers in a minimal counterexample

Two different readers of the same primary cannot be forced
by the same setting. Otherwise both vanish, along with two
successor gates. If the first two successors coincide, their
common output is forced and the next gate vanishes as well.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I : Finset (Bit n)} {D : Finset (Node n)} {g h b d : Node n}
  {u v f : Bit n} {s t : Bool} {τ : BitString n → BitString n}

theorem Pair.forced (hg : Pair g s u v) (ht : Restrict I u s τ) :
    Forced τ g.out := by
  rw [hg.2]
  exact ⟨s,funext fun x => by simp [join,ht.force]⟩

theorem force_setting (h : u ∈ g.args) :
    ∃ s, ∀ τ, Restrict I u s τ → Forced τ g.out := by
  rcases describe h with rfl | ⟨a,v,ha⟩
  · exact ⟨false,fun _ ht => ⟨true,funext fun x => congrArg Bool.not (ht.force x)⟩⟩
  exact ⟨a,fun _ ht => ha.forced ht⟩

structure Readers (D : Finset (Node n)) (u : Bit n) (g h : Node n) : Prop where
  first : g ∈ D
  second : h ∈ D
  ne : g ≠ h
  reads : u ∈ g.args
  reads' : u ∈ h.args

theorem Readers.swap (r : Readers D u g h) : Readers D u h g :=
  ⟨r.second,r.first,r.ne.symm,r.reads',r.reads⟩

namespace Critical

variable (c : Critical I D f)
include c

theorem unique_next (hu : u ∈ I) (hr : Readers D u g h)
    (ht : Restrict I u s τ) (hf : Forced τ g.out)
    (hb : b ∈ D) (hb' : g.out ∈ b.args) (hd : d ∈ D) (hd' : g.out ∈ d.args) : b = d := by
  have h₁ := c.new hr.first
  have h₂ := c.no_adjacent hu hr.first hr.second hr.reads hr.reads'
  exact c.third_unique hu ht (ht.forced.lost hr.first hr.reads)
    (ht.forced.lost hr.second hr.reads') hr.ne
    (hf.lost hb hb') (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    (hf.lost hd hd') (by rintro rfl; contradiction) (by rintro rfl; contradiction)

theorem separate (hu : u ∈ I) (hr : Readers D u g h)
    (ht : Restrict I u s τ) (hf : Forced τ g.out) (hf' : Forced τ h.out) : False := by
  obtain ⟨j,hj,hg⟩ := c.next hu ht hr.first hf
  obtain ⟨k,hk,hh⟩ := c.next hu ht hr.second hf'
  have h₁ := c.new hr.first
  have h₂ := c.new hr.second
  have h₃ := c.no_adjacent hu hr.first hr.second hr.reads hr.reads'
  have h₄ := c.no_adjacent hu hr.second hr.first hr.reads' hr.reads
  have hj' (d : Node n) := c.third_unique (d := d) hu ht (ht.forced.lost hr.first hr.reads)
    (ht.forced.lost hr.second hr.reads') hr.ne
    (hf.lost hj hg) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  have hjk := hj' k (hf'.lost hk hh) (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  subst k
  have hforce := hf.pair hf' (c.distinct hr.first hr.second hr.ne) hg hh
  obtain ⟨l,hl,hj''⟩ := c.next hu ht hj hforce
  have h₅ := c.acyclic hr.first hj hg
  have h₆ := c.acyclic hr.second hj hh
  have hl' := hj' l (hforce.lost hl hj'') (by rintro rfl; contradiction) (by rintro rfl; contradiction)
  exact c.new hj (hl'.symm ▸ hj'')

theorem no_flip (u : Bit n) (hu : u ∈ I) : Node.flip u ∉ D := by
  intro hg
  obtain ⟨b,hb,hv,he⟩ := c.other u hu hg
  obtain ⟨a,ha⟩ := force_setting (I := I) hv
  obtain ⟨σ,hσ⟩ := c.independent.restrict hu a
  exact c.separate hu ⟨hb,hg,he,hv,mem_singleton_self _⟩ hσ (ha σ hσ)
    ⟨!a,funext fun x => congrArg Bool.not (hσ.force x)⟩

theorem reader_pair (hu : u ∈ I) (hg : g ∈ D) (h : u ∈ g.args) :
    ∃ s v, Pair g s u v := (describe h).resolve_left
      (fun he => c.no_flip _ hu (he ▸ hg))

theorem unique_pair (hu : u ∈ I) (hg : g ∈ D) (hh : h ∈ D)
    {w : Bit n} (hp : Pair g s u v) (hq : Pair h s u w) : g = h := by
  by_contra he
  obtain ⟨σ,hσ⟩ := c.independent.restrict hu s
  exact c.separate hu ⟨hg,hh,he,hp.left,hq.left⟩ hσ (hp.forced hσ) (hq.forced hσ)

theorem opposite (hu : u ∈ I) (hg : g ∈ D) (hp : Pair g s u v)
    (hh : h ∈ D) (hr : u ∈ h.args) (he : h ≠ g) : ∃ w, Pair h (!s) u w := by
  obtain ⟨a,w,ha⟩ := c.reader_pair hu hh hr
  have hne : a ≠ s := by rintro rfl; exact he (c.unique_pair hu hh hg ha hp)
  have heq : a = !s := by cases a <;> cases s <;> first | contradiction | rfl
  exact ⟨w,heq ▸ ha⟩

end Critical

end QGCT.Gap.Slices.Full
