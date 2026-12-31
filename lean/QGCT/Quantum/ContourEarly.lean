module

public import QGCT.Quantum.ContourReveal
public import QGCT.Quantum.SpireMuted

/-!
# Order constraints on the remaining exit
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B : Finset (Fin C.size)} {S T R : Finset (Fin n)}

open scoped Classical

namespace ControlledCut

variable (a : D.ControlledCut i U B H)

/-- If all uncontrolled entries and the direct boundary are later than v,
variation inside the cube cannot reach v outside the cut. -/
lemma still (hv : v ∈ D.live) (hn : v ∉ U)
    (he : ∀ g ∈ B ∪ H, v < g)
    (hr : ∀ g ∈ B, ∀ q ∈ D.readers (.input (a.label g)), q ∉ U → v < q)
    (px : π x) (py : π y) (hxy : Varies x y a.labels) (hx : Fixed x D.z a.pins) :
    sig C v x = sig C v y := by
  by_contra ne
  let Q := (D.live \ U).filter fun q => sig C q x ≠ sig C q y
  have hm : v ∈ Q := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hv,hn⟩,ne⟩
  let q := Q.min' ⟨v,hm⟩
  have hq : q ∈ Q := Q.min'_mem _
  obtain ⟨hl,hne⟩ := mem_filter.mp hq
  obtain ⟨hl,hu⟩ := mem_sdiff.mp hl
  have before (t) (h : t ∈ D.live) (ho : t < q) (h' : sig C t x ≠ sig C t y) :
      t ∈ U := by
    by_contra hf
    exact (Q.min'_le t (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h,hf⟩,h'⟩)).not_gt ho
  have hs : D.Shielded x y q := by
    constructor
    · exact fun _ hi => screenPins_lock hx (by_contra fun h => hi (hxy _ h))
    intro t h ho h' j hj
    exact hx _ (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨t,before _ h ho h',hj⟩)))
  obtain ⟨w,hw,hh⟩ := D.honest px py (fun _ e => hxy _ (fun f => e (a.sub f))) hl hs hne
  apply (Q.min'_le _ hm).not_gt
  change v < q
  cases w with
  | input j =>
    have hj : j ∈ a.labels := by_contra fun hf => hh (hxy _ hf)
    have hq' : q ∈ D.readers (.input j) := mem_filter.mpr ⟨hl,hw⟩
    rcases mem_insert.mp hj with rfl|h
    · exact he q (mem_union_right _ ((mem_union.mp (a.raw hq')).resolve_left hu))
    obtain ⟨g,hg,rfl⟩ := mem_image.mp h
    exact hr _ hg _ hq' hu
  | gate t =>
    obtain ⟨ht,ho⟩ := D.prior _ _ hw
    have h := a.enclosed _ (before _ ht ho hh) (mem_filter.mpr ⟨hl,hw⟩)
    rw [union_assoc] at h
    exact he q ((mem_union.mp h).resolve_left hu)

variable (e : D.ControlledCut i U B H)

/-- The only exceptional reader still free must copy the projected bit whenever
its operand lies earlier than the boundary and all external control
readers. Internal readers may precede that operand. -/
theorem reveal (main : D.Pair h b (.input i) (.gate v)) (hn : v ∉ U)
    (hl : ∀ q ∈ H, v < q)
    (fixed : ∀ y, Varies x y e.labels → ∀ q ∈ H, q ≠ h → sig C q y = sig C q x)
    (hr : ∀ g ∈ B, ∀ q ∈ D.readers (.input (e.label g)), q ∉ U → v < q)
    (hx : Fixed x D.z e.pins) (hh : Fixed x D.z (D.context h))
    (hp : ∀ y, Varies x y e.labels → π y ∧ sig C D.out y = y i) :
    sig C v x = !b ∧ sig C h x = x i := by
  obtain ⟨y,hy,q,hq,ne⟩ := e.variation hx hp
  obtain rfl := show q = h from by_contra (fun e => ne (fixed _ hy _ hq e))
  have px := (hp x (fun _ _ => rfl)).1
  have py := (hp y hy).1
  have after : ∀ g ∈ B ∪ H, v < g := by
    intro g hg
    rcases mem_union.mp hg with hg|hg
    · exact hr _ hg _ (e.read _ hg).left (e.direct _ hg)
    exact hl _ hg
  have he := e.still (D.prior _ _ (feeds main.right)).1 hn after hr px py hy hx
  have h₁ := main.swap.equation px hh
  have h₂ := main.swap.equation py (D.fixed_other (fun _ f => hy _ (fun t => f (e.sub t))) hh)
  change sig C q x = operation b (sig C v x) (x i) at h₁
  change sig C q y = operation b (sig C v y) (y i) at h₂
  rw [← he] at h₂
  have h₃ : sig C v x ≠ b := by
    intro h
    rw [h,merge_forces] at h₁ h₂
    exact ne (h₂.trans h₁.symm)
  have h₄ : sig C v x = !b := by
    cases ht : sig C v x <;> cases b <;> simp [ht] at h₃ ⊢
  refine ⟨h₄,?_⟩
  rw [h₁,h₄]
  cases b <;> rfl

end ControlledCut

end QGCT.Quantum.Residual.Frame
