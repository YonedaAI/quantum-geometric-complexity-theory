module

public import QGCT.Gap.ExactOrStep

/-!
# Initial warnings with their actual signs

Every nonflat input consumes at most one inversion token.
Suppressing a forced input gives an alarm in a permitted
orientation, paid by the suppressed input itself.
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

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def alerts (P : Scheme D) (A : Book n) (ρ : Slice n r) :=
  ρ.hidden.filter (fun j => Good P A ρ (source (ρ.free j)))

theorem outside_varies (e : Vertex ⊕ Fin r ≃ Fin n) (p : Row) (j : Fin r) :
    ¬Flat (install e p) (source (e (.inr j))) := by
  intro h
  have hh := h (point j)
  simp [source,point,ground] at hh


theorem input_ready (ha : ∀ i, source i ∘ shift A.offset ∈ A)
    (hq : Aligned ρ A.offset b) (U : Finset (Wire n)) (hu : U ⊆ base n) :
    ∃ m, ∃ Q : Program signature r m, m ≤ ∑ x ∈ U, A.due ρ x ∧ Q.cost bcost = 0 ∧
      ∀ x ∈ U, ¬Flat ρ.map x → Ready ρ A b Q ∅ x := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,.empty,by simp,rfl,by simp⟩
  | @insert x U hx ih =>
    obtain ⟨m,Q,hm,hc,hp⟩ := ih ((subset_insert _ _).trans hu)
    obtain ⟨i,rfl⟩ := mem_base.mp (hu (mem_insert_self _ _))
    rw [sum_insert hx]
    by_cases hl : ¬Flat ρ.map (source i)
    · let σ : Slice n r := {ρ with dark := fun _ => True, zero := trivial}
      have hv : Models ρ b Q ∅ (source i ∘ shift A.offset) :=
        source_model (ρ:=σ) hq (fun h => hl (fun s => h s trivial))
      obtain ⟨k,Q',hq',hs,hk,he⟩ := supply hv (ha i)
      rw [Book.tag_primary] at hs hk
      refine ⟨k,Q',by omega,he.trans hc,?_⟩
      intro y hy hly
      rcases mem_insert.mp hy with rfl|hy
      · exact hs
      exact (hp _ hy hly).mono hq'
    refine ⟨m,Q,by omega,hc,?_⟩
    intro y hy hly
    rcases mem_insert.mp hy with rfl|hy
    · exact (hl hly).elim
    exact hp _ hy hly

theorem input_warning {j : Fin r} (h : Good P A (cofactor e g hg p) (source (e (.inr j))))
    (hs : Ready (cofactor e g hg p) A b Q ∅ (source (e (.inr j)))) :
    ∃ w, Stock b Q w ∧ A.Allows (w (ground r)) ∧
      ∀ s t, w s = w t ↔ s j = t j := by
  have hh := (h.source (mem_base.mpr ⟨_,rfl⟩)).resolve_left (outside_varies e p j)
  obtain ⟨u,he,hu,w,hw,hv⟩ := hs.signal hh
  have he' (s : BitString r) : w s = u (install e p s) := hv _ (by simp [DetectorsQuiet])
  refine ⟨w,hw,by rw [he']; exact hu,?_⟩
  intro s t
  rw [he',he']
  have hl : A.tag u (install e p s) = A.tag u (install e p t) ↔ s j = t j := by
    rw [he]
    simp [source]
  simpa [Book.tag] using hl

theorem start (ha : ∀ i, source i ∘ shift A.offset ∈ A)
    (hq : Aligned (cofactor e g hg p) A.offset b) :
    let ρ := cofactor e g hg p
    Budget P A ρ b ∅ (∑ x ∈ base n, A.due ρ x) (alerts P A ρ).card := by
  let ρ := cofactor e g hg p
  obtain ⟨m,Q,hm,hc,hp⟩ := input_ready ha hq _ Finset.Subset.rfl
  have hh (j : ↥(alerts P A ρ)) : ∃ w, Stock b Q w ∧ A.Allows (w (ground r)) ∧
      ∀ s t, w s = w t ↔ s j.val = t j.val :=
    input_warning (j:=j.val) (mem_filter.mp j.property).2
      (hp _ (mem_base.mpr ⟨_,rfl⟩) (outside_varies e p j.val))
  choose warning hstock hgood hval using hh
  let W := univ.image warning
  have hw : W.card ≤ (alerts P A ρ).card := by
    simpa [W] using (card_image_le (s:=univ) (f:=warning))
  refine ⟨m,Q,W,⟨?_,?_,?_,?_,?_⟩,by omega,by rw [hc,zero_add]; exact hw⟩
  · intro w hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact hstock _
  · intro w hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact hgood _
  · intro s ht w hw
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    exact (hval _ _ _).mpr ((mem_filter.mp (mem_filter.mp j.property).1).2 s ht)
  · intro x hx hg' s hq'
    rw [union_empty] at hx
    obtain ⟨i,rfl⟩ := mem_base.mp hx
    obtain ⟨j,rfl⟩ := e.surjective i
    cases j with
    | inl j => simp [source,cofactor,ref]
    | inr j =>
      have hj : j ∈ ρ.hidden := mem_filter.mpr ⟨mem_univ _,fun a ha => by
        simpa [source,ρ,cofactor,ground] using hg'.cold a ha⟩
      have hu : j ∈ alerts P A ρ := mem_filter.mpr ⟨hj,hg'⟩
      let k : ↥(alerts P A ρ) := ⟨j,hu⟩
      have hv := (hval k s (ground r)).mp (hq' _ (mem_image_of_mem warning (mem_univ k)))
      simpa [source,ρ,cofactor,ref,k] using hv
  intro x hx hn
  rw [union_empty] at hx
  exact ((hp x hx (fun h => hn (.flat h))).active hn).mono Set.Subset.rfl (empty_subset _)

end QGCT.Gap.PairTests.Isolation.ExactOr
