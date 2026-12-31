module

public import QGCT.Gap.GuardXorThird

/-!
# Two additional losses forced by the negative transition

The first binary consumer of the sole inverted wire
cannot be the output. On a suitable slice its value at
the corner agrees with the negative change. Neither it
nor the next binary gate on that path can be among the
three ordinary losses.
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

theorem adverse_child (H : Anchors p z g) (hd : d ∈ nodes p) (hr : d.reads z) :
    ∃ c, opposite c d.out := by
  rcases binary hd with he|he
  · refine ⟨true,?_⟩
    unfold opposite
    rcases hr with hr|hr <;> rw [he,← hr] <;> simp [adverse (H.endpoints true)]
  refine ⟨false,?_⟩
  unfold opposite
  rcases hr with hr|hr <;> rw [he,← hr] <;> simp [adverse (H.endpoints false)]

theorem negative_pair (H : Anchors p z g) (hs : g s = true) :
    ∃ d ∈ nodes p, ∃ e ∈ nodes p, d ≠ e ∧ d.reads z ∧ e.reads d.out ∧
      Pulse true s d.out ∧ Pulse true s e.out := by
  let E : Pool (r+1) := insert z {u | ∃ d ∈ nodes p, d.reads z ∧ d.out = u}
  have hi (i) (h : Pulse true s (source i)) : source i ∈ E :=
    Bool.noConfusion (source_pulse h).2
  have hz (u) (h : u ∈ flipped p) (_ : Pulse true s u) : u ∈ E := by
    rw [H.toLone.prefix.1 u h]
    exact Set.mem_insert _ _
  have hh : balancedLift g ∉ E := by
    intro h
    have he : ∃ c, opposite c (balancedLift g) := by
      rcases Set.mem_insert_iff.mp h with he|⟨d,hd,hr,he⟩
      · exact ⟨true,he.symm ▸ H.endpoints _⟩
      rw [← he]
      exact adverse_child H hd hr
    obtain ⟨c,hc⟩ := he
    exact hc ((H.positive c).up c)
  have hu : Pulse true s (balancedLift g) := by rw [← hs]; exact lifted _ _
  obtain ⟨e,he,hx⟩ := boundary hi hz H.out hh hu
  obtain ⟨u,hu,hr,hv⟩ := hx.via
  rcases Set.mem_insert_iff.mp hu with rfl|⟨d,hd,hz,rfl⟩
  · exact (hx.fresh (Set.mem_insert_of_mem _ ⟨e,he,hr,rfl⟩)).elim
  exact ⟨d,hd,e,he,fun h => hx.fresh (Set.mem_insert_of_mem _ ⟨d,hd,hz,by rw [h]⟩),
    hz,hr,hv,hx.pulse⟩

theorem not_old (hd : d ∈ nodes p) (hs : Pulse true s d.out) (hc : opposite c d.out)
    (hgood : ∀ f ∈ old p c, Good s c f) :
    d ∉ old p c ∧ ¬Flat (Xor.pin c) d.out := by
  have hn : d ∉ old p c := fun h => hc (((hgood _ h).resolve_left (not_not_intro hs)).up c)
  exact ⟨hn,fun hf => hn (mem_filter.mpr ⟨hd,hs.live,Or.inl hf⟩)⟩

theorem next_not_old (he : e ∈ nodes p) (hr : e.reads d.out)
    (hd : Pulse true s d.out) (hs : Pulse true s e.out)
    (hc : opposite c d.out) (hn : ¬ Flat (Xor.pin c) d.out)
    (hgood : ∀ f ∈ old p c, Good s c f) : e ∉ old p c := by
  intro h
  have hh : e.out (Xor.pin c (corner r c)) ≠ e.out (Xor.pin c s) := by
    rw [((hgood _ h).resolve_left (not_not_intro hs)).up c,hs.down c]
    cases c <;> decide
  have same (u : Wire (r+1)) (h : Flat (Xor.pin c) u) :
      u (Xor.pin c (corner r c)) = u (Xor.pin c s) := (h _).trans (h _).symm
  have h₀ : d.out (Xor.pin c (corner r c)) = d.out (Xor.pin c s) :=
    (adverse hc).trans (hd.down c).symm
  have hp := (mem_filter.mp h).2.2
  apply hh
  have ha : e.left (Xor.pin c (corner r c)) = e.left (Xor.pin c s) ∧
      e.right (Xor.pin c (corner r c)) = e.right (Xor.pin c s) := by
    rcases hp with h|h
    · exact (hh (same _ h)).elim
    rcases hr with h'|h' <;> rw [← h'] at h ⊢
    · exact ⟨h₀,same _ (h.resolve_left hn)⟩
    exact ⟨same _ (h.resolve_right hn),h₀⟩
  rcases binary he with hb|hb
  · rw [hb]; exact congrArg₂ Bool.and ha.1 ha.2
  rw [hb]; exact congrArg₂ Bool.or ha.1 ha.2

theorem five (H : Anchors p z g) (hg : ¬Static g) (hk : k ≤ baseline g ∅ + 3) :
    ∃ c, 5 ≤ (lost (Bad c) p).card := by
  obtain ⟨s,hs⟩ := nonstatic_values hg true
  obtain ⟨d,hd,e,he,hne,hdz,hed,hd',he'⟩ := negative_pair H hs
  obtain ⟨c,hc⟩ := adverse_child H hd hdz
  obtain ⟨hcard,hgood⟩ := ordinary H hs hg hk c
  obtain ⟨hn,hflat⟩ := not_old hd hd' hc hgood
  have hen := next_not_old he hed hd' he' hc hflat hgood
  have hsub : insert d (insert e (old p c)) ⊆ lost (Bad c) p := by
    rw [insert_subset_iff,insert_subset_iff]
    refine ⟨loses hd hd'.live hdz (Or.inr (H.endpoints c)),
      loses he he'.live hed (Or.inr hc),?_⟩
    intro f hf
    obtain ⟨hm,hl,hv⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨hm,hl,?_⟩
    rcases hv with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    exact Or.inr (Or.inr (Or.inl h))
  exact ⟨c,by simpa [hne,hn,hen,hcard] using card_le_card hsub⟩

end Apex


end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
