module

public import QGCT.Quantum.OutletChamber

/-!
# Turning a closed region into a controlled boundary
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {J B : Finset (Fin C.size)}

variable {τ r' l' : ℕ}

/-- Include immediate direct readers as needed to close a region.
Only the readers of the target must be internal. -/
structure Box (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (i : Fin n) (U : Finset (Fin C.size)) : Prop where
  target : i ∈ D.selected k X Y
  raw : D.readers (.input i) ⊆ U
  enclosed : ∀ g ∈ U, g ∉ D.frontline k X Y → g ∉ D.readers (.input i) →
    D.localGate k g ∧ D.exits g ⊆ U
  holds : ∃ f : Bool, ∀ g ∈ D.readers (.input i), g ≠ D.out ∧ D.weight g ≤ k ∧ D.exits g ⊆ U ∧
    ((g ∈ D.binary ∧ f = false) ∨ (f = true ∧ D.form g = .pass (.lit (.input i) false)))

lemma localGate.pair (a : D.standard) (h : D.localGate k g) :
    ∃ b u v, D.Pair g b u v := by
  rcases shape a (D.binary_mass h.1) with ⟨p,hp⟩|⟨b,p,w,hp⟩
  · have := D.mem_binary.mp h.1
    rw [hp] at this
    cases this
  exact ⟨b,p,w,Or.inl hp⟩

theorem Box.fence (a : D.Regular k P X Y) (F : D.Box k X Y i U) :
    ∃ L B, ∃ H : D.Fence i L B, L ⊆ U ∧ B ⊆ U ∧
      (∀ g ∈ L, g ≠ D.out ∧ D.weight g ≤ k) ∧ (∀ j ∈ H.labels, j ∈ D.selected k X Y) := by
  obtain ⟨f,hf⟩ := F.holds
  let L := U.filter fun g => g ∉ D.frontline k X Y ∨ g ∈ D.readers (.input i)
  let B := (U \ L).filter fun g => ∃ h ∈ L, g ∈ D.exits h
  have hL : L ⊆ U := filter_subset _ _
  have hB : B ⊆ U := (filter_subset _ _).trans sdiff_subset
  have ho (g) (hg : g ∈ L) : (g ≠ D.out ∧ D.weight g ≤ k) ∧ D.exits g ⊆ U ∧
      ((∃ b u v, D.Pair g b u v ∧ (g ∈ D.readers (.input i) → f = false)) ∨
      (f = true ∧ g ∈ D.live ∧ D.form g = .pass (.lit (.input i) false))) := by
    by_cases he : g ∈ D.readers (.input i)
    · obtain ⟨hn,hw,hs,hj⟩ := hf _ he
      refine ⟨⟨hn,hw⟩,hs,?_⟩
      rcases hj with ⟨hb,hf⟩|⟨hb,hf⟩
      · have h : D.localGate k g := ⟨hb,hn,hw⟩
        obtain ⟨b,u,v,hp⟩ := h.pair a.standard
        exact Or.inl ⟨b,u,v,hp,fun _ => hf⟩
      exact Or.inr ⟨hb,(mem_filter.mp he).1,hf⟩
    have hn := ((mem_filter.mp hg).2).resolve_right he
    obtain ⟨h,hs⟩ := F.enclosed _ (hL hg) hn he
    obtain ⟨b,u,v,hp⟩ := h.pair a.standard
    exact ⟨h.2,hs,Or.inl ⟨b,u,v,hp,fun e => (he e).elim⟩⟩
  have hr : D.readers (.input i) ⊆ L :=
    fun _ h => mem_filter.mpr ⟨F.raw h,Or.inr h⟩
  have h (g) (hg : g ∈ B) :
      ∃ j r b, j ∈ D.selected k X Y ∧ r ∈ L ∧ D.Pair g b (.input j) (.gate r) := by
    obtain ⟨hu,r,hr,hg'⟩ := mem_filter.mp hg
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hu
    have hd : g ∈ D.frontline k X Y := by
      by_contra he
      exact hn (mem_filter.mpr ⟨ht,Or.inl he⟩)
    obtain ⟨j,hj,q,hq⟩ := front hd
    obtain ⟨b,hb⟩ := a.two (safe_reader hj hq.first).clear.mass hq.first hg' (by simp)
    exact ⟨j,r,b,hj,hr,hb⟩
  let _ : Nonempty (Fin n) := ⟨i⟩
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! label parent bit H using h
  have nt {g} (hg : g ∈ B) : label g ≠ i := by
    intro e
    exact (mem_sdiff.mp (mem_filter.mp hg).1).2 (hr (e ▸ (H _ hg).2.2.left))
  have he (g) (hg : g ∈ L) : D.exits g ⊆ L ∪ B := by
    intro q hq
    by_cases hu : q ∈ L
    · exact mem_union_left _ hu
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(ho _ hg).2.1 hq,hu⟩,g,hg,hq⟩)
  let E : D.Fence i L B := {
    label := label
    parent := parent
    bit := bit
    reverse := f
    active := active_selected F.target
    controls := fun _ hg => active_selected (H _ hg).1
    raw := hr
    not_target := nt
    mono := fun _ hg => (ho _ hg).2.2
    exit := he
    outside := fun _ hg => (mem_sdiff.mp (mem_filter.mp hg).1).2
    inside := fun _ hg => (H _ hg).2.1
    pair := fun _ hg => (H _ hg).2.2
    limit := by
      intro g hg r hr ne e t ht
      have htt : D.Twins (label g) g r :=
        ⟨(H _ hg).2.2.left,e.symm ▸ (H _ hr).2.2.left,ne⟩
      rw [a.twins (H _ hg).1 htt] at ht
      simpa using ht }
  refine ⟨L,B,E,hL,hB,fun _ h => (ho _ h).1,?_⟩
  exact insert_subset F.target (image_subset_iff.mpr fun _ hg => (H _ hg).1)

open QGCT.BooleanSemantics (directedHamiltonian)

theorem Box.size {m : ℕ} {C : Circuit signature (m*m) 1}
    {D : Frame C (arcInputs m) (fun _ => True)} {X : Finset (Fin (m*m))}
    {Y U : Finset (Fin C.size)} {i : Fin (m*m)}
    (a : D.Regular k P X Y) (F : D.Box k X Y i U) (hb : D.Bound K)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) (hu : U.card ≤ τ) :
    m ≤ Fence.allowance K k τ := by
  obtain ⟨L,B,E,hl,hB,hg,hj⟩ := F.fence a
  have ho : D.out ∉ L := fun h => (hg _ h).1 rfl
  exact (E.width hc ho).trans (E.cost hb ((card_le_card hl).trans hu)
    ((card_le_card hB).trans hu) (fun _ h => affordable (hj _ h)) (fun _ h => le_trans (Nat.le_add_right _ _) (hg _ h).2))

end Frame
end QGCT.Quantum.Residual
