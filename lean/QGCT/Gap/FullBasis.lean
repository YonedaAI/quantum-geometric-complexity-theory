module

public import QGCT.Gap.FullClosure

/-!
# Independent primary signals and sensitivity on every fiber

The ambient cube is held fixed. Restricting a primary replaces
it by a constant while preserving the others. Negating a primary
can instead be absorbed into the choice of basis.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Full

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n : ℕ} {I : Finset (Bit n)} {u v f : Bit n} {a : Bool} {τ : BitString n → BitString n}

def Independent (I : Finset (Bit n)) :=
  ∀ ω : Bit n → Bool, ∃ x, ∀ u ∈ I, u x = ω u

def Sensitive (I : Finset (Bit n)) (f : Bit n) :=
  ∀ u ∈ I, ∀ x y, u x ≠ u y → (∀ v ∈ I, v ≠ u → v x = v y) → f x ≠ f y

structure Restrict (I : Finset (Bit n)) (u : Bit n) (a : Bool)
    (τ : BitString n → BitString n) : Prop where
  force : ∀ x, u (τ x) = a
  preserve : ∀ v ∈ I, v ≠ u → ∀ x, v (τ x) = v x

theorem Independent.subset {J : Finset (Bit n)} (h : Independent I) (hs : J ⊆ I) :
    Independent J := by
  intro ω
  obtain ⟨x,hx⟩ := h ω
  exact ⟨x,fun _ hv => hx _ (hs hv)⟩

theorem Independent.restrict (h : Independent I) (hu : u ∈ I) (a : Bool) :
    ∃ τ, Restrict I u a τ := by
  choose τ hτ using fun x => h (fun v => if v = u then a else v x)
  exact ⟨τ,fun x => by simpa using hτ x _ hu,
    fun v hv he x => by simpa [he] using hτ x _ hv⟩

theorem Independent.toggle (h : Independent I) (hu : u ∈ I) (x : BitString n) :
    ∃ y, u x ≠ u y ∧ ∀ v ∈ I, v ≠ u → v x = v y := by
  obtain ⟨τ,hτ⟩ := h.restrict hu (!(u x))
  exact ⟨τ x,by simp [hτ.force],fun v hv he => (hτ.preserve v hv he x).symm⟩

theorem Independent.not_fixed (h : Independent I) (hu : u ∈ I) : ¬Fixed u := by
  obtain ⟨x,hx,_⟩ := h.toggle hu (fun _ => false)
  rintro ⟨b,hb⟩
  exact hx (by rw [hb])

theorem Restrict.sensitive (hτ : Restrict I u a τ) (hf : Sensitive I f) :
    Sensitive (I.erase u) (f ∘ τ) := by
  intro v hv x y he hh
  obtain ⟨hne,hv'⟩ := mem_erase.mp hv
  apply hf v hv' (τ x) (τ y)
  · rwa [hτ.preserve v hv' hne,hτ.preserve v hv' hne]
  intro t ht htv
  by_cases htu : t = u
  · subst t
    rw [hτ.force,hτ.force]
  rw [hτ.preserve t ht htu,hτ.preserve t ht htu]
  exact hh t (mem_erase.mpr ⟨htu,ht⟩) htv

theorem Sensitive.not_fixed (hf : Sensitive I f) (h : Independent I) (hl : 0 < I.card) :
    ¬Fixed f := by
  obtain ⟨u,hu⟩ := card_pos.mp hl
  obtain ⟨y,hy,he⟩ := h.toggle hu (fun _ => false)
  rintro ⟨b,hb⟩
  exact hf u hu _ _ hy he (by rw [hb])

theorem Sensitive.ne_input (hf : Sensitive I f) (h : Independent I)
    (hl : 2 ≤ I.card) (hu : u ∈ I) : f ≠ u := by
  have he : 0 < (I.erase u).card := by rw [card_erase_of_mem hu]; omega
  obtain ⟨v,hv⟩ := card_pos.mp he
  obtain ⟨hne,hv'⟩ := mem_erase.mp hv
  obtain ⟨y,hy,hh⟩ := h.toggle hv' (fun _ => false)
  rintro rfl
  exact hf v hv' _ _ hy hh (hh _ hu hne.symm)

theorem Sensitive.not_source (hf : Sensitive I f) (h : Independent I)
    (hl : 2 ≤ I.card) : ¬Source I f :=
  fun hs => hs.elim (fun hu => hf.ne_input h hl hu rfl) (hf.not_fixed h (by omega))

def switch (I : Finset (Bit n)) (u : Bit n) := insert (inv u) (I.erase u)

theorem Independent.neg_absent (h : Independent I) (hu : u ∈ I) : inv u ∉ I := by
  obtain ⟨x,hx⟩ := h (fun _ => true)
  intro hv
  have he := hx _ hv
  simp [inv,hx _ hu] at he

theorem switch_card (h : Independent I) (hu : u ∈ I) : (switch I u).card = I.card := by
  unfold switch
  rw [card_insert_of_notMem (fun h' => h.neg_absent hu (mem_erase.mp h').2),
    card_erase_of_mem hu,Nat.sub_add_cancel (card_pos.mpr ⟨u,hu⟩)]

theorem Independent.switch (h : Independent I) (hu : u ∈ I) :
    Independent (Full.switch I u) := by
  intro ω
  obtain ⟨x,hx⟩ := h (fun v => if v = u then !(ω (inv u)) else ω v)
  refine ⟨x,?_⟩
  intro v hv
  rcases mem_insert.mp hv with rfl | hv
  · simp [inv,hx u hu]
  exact (hx v (mem_erase.mp hv).2).trans (ite_eq_right (mem_erase.mp hv).1)

theorem Sensitive.switch (hf : Sensitive I f) (h : Independent I) (hu : u ∈ I) :
    Sensitive (Full.switch I u) f := by
  intro v hv x y he hh
  rcases mem_insert.mp hv with rfl | hv
  · apply hf u hu x y (fun e => he (congrArg Bool.not e))
    intro w hw hw'
    exact hh w (mem_insert_of_mem (mem_erase.mpr ⟨hw',hw⟩))
      (fun h' => h.neg_absent hu (h' ▸ hw))
  obtain ⟨hne,hv'⟩ := mem_erase.mp hv
  apply hf v hv' x y he
  intro w hw hw'
  by_cases he' : w = u
  · subst w
    have ht := hh (inv u) (mem_insert_self _ _) (fun he => h.neg_absent hu (he.symm ▸ hv'))
    simpa [inv] using ht
  exact hh w (mem_insert_of_mem (mem_erase.mpr ⟨he',hw⟩)) hw'

end QGCT.Gap.Slices.Full
