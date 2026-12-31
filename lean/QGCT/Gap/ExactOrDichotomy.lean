module

public import QGCT.Gap.ExactOrGood

/-!
# No mixing when all favored pinnings are tight

An outside input to a gate rules out a controlling
suppressed input. Thus every signal is either suppressed
at all favored pins or insensitive to the pin throughout
the common family of rejected exterior assignments.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

def Tidy (P : Scheme D) (A : Book n) (e : Vertex ⊕ Fin r ≃ Fin n)
    (hg : g (ground r) = false) (l : Vertex) :=
  ∀ p, Favored l p → noWaste P A (cofactor e g hg p)

def Always (P : Scheme D) (A : Book n) (e : Vertex ⊕ Fin r ≃ Fin n)
    (hg : g (ground r) = false) (l : Vertex) (x : Wire n) :=
  ∀ p, Favored l p → Good P A (cofactor e g hg p) x

def Never (P : Scheme D) (A : Book n) (e : Vertex ⊕ Fin r ≃ Fin n)
    (hg : g (ground r) = false) (l : Vertex) (x : Wire n) :=
  ∀ p, Favored l p → ¬Good P A (cofactor e g hg p) x

def Uniform (P : Scheme D) (A : Book n) (e : Vertex ⊕ Fin r ≃ Fin n)
    (hg : g (ground r) = false) (l : Vertex) (x : Wire n) :=
  Always P A e hg l x ∨ (Never P A e hg l x ∧ Ignores e (Negative g) l x)

theorem uniform_input (hg : g (ground r) = false) (hx : x ∈ base n) :
    Uniform P A e hg l x := by
  obtain ⟨i,rfl⟩ := mem_base.mp hx
  obtain ⟨j,rfl⟩ := e.surjective i
  cases j with
  | inl j => exact Or.inl (fun p _ => .flat (by intro s; simp [source,cofactor]))
  | inr j =>
    by_cases h : Always P A e hg l (source (e (.inr j)))
    · exact Or.inl h
    refine Or.inr ⟨?_,by intro p q _ _ a _; simp [source]⟩
    intro p _ hp
    apply h
    intro q _
    exact hp.move (fun _ => Iff.rfl) (by intro s; simp [source,cofactor])
      (fun h => (P.fresh _ h (mem_base.mpr ⟨_,rfl⟩)).elim)

theorem never_controls (ht : Tidy P A e hg l) (hz : z ∈ P.gates) (hx : x ∈ P.args z)
    (hy : y ∈ P.args z) (hn : Never P A e hg l y) (ha : Always P A e hg l x) :
    Ignores e (Negative g) l x := by
  by_contra hh
  have hc : Concentrated e (Negative g) l x := fun p hp => (ha _ hp).cold
  obtain ⟨β,hβ⟩ := stops hz hx
  obtain ⟨p,hp,h⟩ := hc.attains hh β
  have hu := h _ hg
  have he : Controls (cofactor e g hg p) x z := fun t he => hβ _ _ (he.trans hu) hu
  exact hn _ hp (ht _ hp _ hz (Or.inr ⟨_,hx,ha _ hp,he⟩) _ hy)

theorem mixed_low (ht : Tidy P A e hg l) (hz : z ∈ P.gates)
    (hy : y ∈ P.args z) (hn : Never P A e hg l y)
    (hp : Favored l p) (hs : Good P A (cofactor e g hg p) z) :
    HasLow (cofactor e g hg p) A z := by
  have hb : ¬blocked P A (cofactor e g hg p) z :=
    fun hh => hn _ hp (ht _ hp _ hz hh _ hy)
  cases hs with
  | flat h => exact (hb (Or.inl h)).elim
  | low _ h => exact h
  | both _ h => exact (hn _ hp (h _ hy)).elim
  | fixed _ hx h hc => exact (hb (Or.inr ⟨_,hx,h,hc⟩)).elim

theorem mixed_uniform (ht : Tidy P A e hg l) (hz : z ∈ P.gates)
    (hy : y ∈ P.args z) (hn : Never P A e hg l y) (hi : Ignores e (Negative g) l z) :
    Uniform P A e hg l z := by
  by_cases h : Always P A e hg l z
  · exact Or.inl h
  refine Or.inr ⟨?_,hi⟩
  intro p hp hs
  apply h
  intro q hq
  have hc := hi.fixed hg hp hs.cold
  obtain ⟨u,hu,he,hl⟩ := mixed_low ht hz hy hn hp hs
  refine .low (hc _ hq) ⟨u,hu,he,?_⟩
  have hh := hi q p hq hp _ hg
  rw [← he] at hh
  have hy' : u (install e q (ground r)) = u (install e p (ground r)) := by
    simpa [Book.tag] using hh
  change A.Allows (u (install e q (ground r)))
  rw [hy']
  exact hl

theorem uniform (ht : Tidy P A e hg l) (hw : x ∈ P.all) : Uniform P A e hg l x := by
  by_contra hn
  let U := P.all.filter (fun w => ¬Uniform P A e hg l w)
  obtain ⟨z,hz,hm⟩ := U.exists_min_image P.rank ⟨x,mem_filter.mpr ⟨hw,hn⟩⟩
  obtain ⟨hw,h⟩ := mem_filter.mp hz
  have hg' := (P.mem_all.mp hw).resolve_left (fun hx => h (uniform_input hg hx))
  apply h
  have ih (y) (hy : y ∈ P.args z) : Uniform P A e hg l y := by
    by_contra hn
    exact (P.lower hg' hy).not_ge (hm _ (mem_filter.mpr ⟨P.source hg' hy,hn⟩))
  by_cases ha : ∀ x ∈ P.args z, Always P A e hg l x
  · exact Or.inl (fun p hp => .both hg' (fun x hx => ha _ hx p hp))
  push Not at ha
  obtain ⟨y,hy,ha⟩ := ha
  have hn := ((ih _ hy).resolve_left ha).1
  apply mixed_uniform ht hg' hy hn
  intro p q hp hq a ha
  apply same hg'
  intro x hx
  rcases ih x hx with h|h
  · exact never_controls ht hg' hx hy hn h _ _ hp hq _ ha
  exact h.2 _ _ hp hq _ ha

theorem tidy_excess (ht : P.Trimmed f) (hf : Shows e (Negative g) f) (hl : l ∈ selectors) (h : Tidy P A e hg l) :
    4 ≤ ∑ x ∈ goodSet P A (cofactor e g hg (ground 7)), P.excess x := by
  apply (favored_excess ht hf hl).trans
  apply sum_le_sum_of_subset
  intro x hx
  obtain ⟨hw,hn⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hw,?_⟩
  rcases uniform h hw with ha|⟨_,hi⟩
  · exact ha _ (favored_zero _)
  exact (hn (fun p hp => hi p _ hp (favored_zero _) _ hg)).elim

end QGCT.Gap.PairTests.Isolation.ExactOr
