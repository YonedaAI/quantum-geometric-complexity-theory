module

public import QGCT.Gap.GuardXorBoundary

/-!
# Two ordinary losses common to both settings

Each row has a positive change either at the output or
before the unique inverter. Each binary reader misses a
row, so there must be two different reader outputs.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Toggle

open BooleanSemantics
open QGCT.Gap.PairTests.Isolation.Xor (orient)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}
  {c : Bool} {x y : Wire r} {ρ : BitString r → BitString n}

namespace Apex

variable {u v z : Wire (r+1)} {s : BitString r}



variable {d e : Node (r+1)}

def old (p : Program signature (r+1) k) (c : Bool) := lost (Flat (Xor.pin c)) p

theorem old_le (hg : ¬Static g) (hp : balancedLift g ∈ available interpretation p)
    (hk : k ≤ baseline g ∅ + 3) (c : Bool) : (old p c).card ≤ 3 := by
  obtain ⟨j,q,hq,hj⟩ := project_lost (Xor.pin_minor c) p (Flat (Xor.pin c)) (fun _ _ h => h)
  have hw := hq _ hp (Or.inl (Xor.output_live hg c))
  rw [show balancedLift g ∘ Xor.pin c = orient c g by funext x; simp [Xor.pin,orient]] at hw
  have he : baseline g ∅ ≤ j :=
    (baseline_le g ∅ c).trans (poolCost_le q (Set.insert_subset hw (Set.empty_subset _)))
  unfold old
  omega

structure First (p : Program signature (r+1) k) (d : Node (r+1)) : Prop where
  mem : d ∈ nodes p
  reads : d.reads (source 0)
  fresh : d.out ≠ source 0
  live : ¬Static d.out

theorem First.loss (hd : First p d) (c : Bool) : d ∈ old p c :=
  loses hd.mem hd.live hd.reads (Xor.source_flat c)

theorem First.upward (hd : First p d) (s : BitString r) : ¬Pulse true s d.out := by
  intro h
  have h₀ := h.1
  have h₁ := h.2
  have hh := hd.reads
  rcases binary hd.mem with he|he
  · rcases hh with hh|hh <;> rw [he,← hh] at h₀ <;> simp [source,Xor.pin] at h₀
  rcases hh with hh|hh <;> rw [he,← hh] at h₁ <;> simp [source,Xor.pin] at h₁

theorem First.side (hd : First p d) : ∃ c, Flat (Xor.pin c) d.out := by
  have hh := hd.reads
  rcases binary hd.mem with he|he
  · refine ⟨false,fun s => ?_⟩
    rcases hh with hh|hh <;> rw [he,← hh] <;> simp [source,Xor.pin]
  refine ⟨true,fun s => ?_⟩
  rcases hh with hh|hh <;> rw [he,← hh] <;> simp [source,Xor.pin]

theorem First.miss (hd : First p d) : ∃ s, ¬ Pulse false s d.out := by
  by_contra! h
  apply hd.fresh
  funext x
  obtain ⟨b,s,rfl⟩ : ∃ b s, Xor.pin b s = x := ⟨x 0,Fin.tail x,Fin.cons_self_tail x⟩
  simpa [source,Xor.pin] using (h s).up b

theorem Anchors.first (H : Anchors p z g) (hg : ¬Static g) (s : BitString r) :
    ∃ d, First p d ∧ Pulse false s d.out := by
  have hi : ∃ w ∈ available interpretation p, w ≠ source 0 ∧ Pulse false s w := by
    cases he : g s with
    | false =>
      refine ⟨_,H.out,?_,by simpa [he] using lifted g s⟩
      intro hn
      exact Xor.output_live hg false (hn.symm ▸ Xor.source_flat false)
    | true =>
      refine ⟨_,(both H.mem).2,?_,H.before he⟩
      intro hn
      exact H.before_live false (hn.symm ▸ Xor.source_flat false)
  obtain ⟨w,hw,he,hs⟩ := hi
  obtain ⟨d,hd,ha⟩ := positive_exit (Set.mem_singleton (source 0))
    (fun _ h => H.toLone.no_up h) hw he hs
  obtain ⟨u,hu,hr,_⟩ := ha.via
  rw [Set.mem_singleton_iff] at hu
  exact ⟨d,⟨hd,hu ▸ hr,ha.fresh,ha.pulse.live⟩,ha.pulse⟩

theorem Anchors.pair (H : Anchors p z g) (hg : ¬Static g) :
    ∃ d e, First p d ∧ First p e ∧ d.out ≠ e.out := by
  obtain ⟨d,hd,_⟩ := H.first hg (ground r)
  obtain ⟨s,hs⟩ := hd.miss
  obtain ⟨e,he,hu⟩ := H.first hg s
  exact ⟨d,e,hd,he,fun h => hs (h.symm ▸ hu)⟩

theorem First.exhaust {f : Node (r+1)} (hd : First p d) (he : First p e) (hne : d.out ≠ e.out)
    (hf : f ∈ old p c) (hfd : f.out ≠ d.out) (hfe : f.out ≠ e.out)
    (hc : (old p c).card ≤ 3) : old p c = {f,d,e} := by
  have h : ({f,d,e} : Finset (Node (r+1))) ⊆ old p c := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨hf,hd.loss _,he.loss _⟩
  symm
  exact eq_of_subset_of_card_le h (by
    simpa [ne_of_apply_ne Node.out hne,ne_of_apply_ne Node.out hfd,
      ne_of_apply_ne Node.out hfe] using hc)

end Apex


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
