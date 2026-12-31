module

public import QGCT.Quantum.OutletFence

/-!
# Witnessing actual changes in an exposed monotone region
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

open QGCT.Quantum.Surplus (logic logic_force)
open QGCT.Quantum.Escape (required first both ordered)

variable {n k t K : ℕ} {C : Circuit signature n 1} {A : Finset (Fin n)}
  {π : BitString n → Prop} {R : Frame C A π} {i j l : Fin n} {g h r p q : Fin C.size}
  {x y z : BitString n} {P B : Finset (Fin C.size)} {w : Wire n C.size}

open scoped Classical

namespace Prepared

variable (D : R.Prepared i P B)

lemma unchanged (hv : Varies x y D.labels)
    (hs : ∀ r, r < g → D.gate r x ≠ D.gate r y → r ∈ P)
    (ha : ∀ j, g ∈ R.readers (.input j) → x j = y j)
    (hh : ∀ r, g ∈ R.exits r → D.gate r x = D.gate r y) :
    D.gate g x = D.gate g y := by
  by_cases hg : g ∈ R.live
  swap
  · simp [gate,hg]
  rw [D.live hg,D.live hg]
  by_contra he
  have hu : Varies (D.ready x) (D.ready y) R.active :=
    fun _ e => D.same _ _ (hv _ fun h => e (D.labels_sub h))
  have hp : R.Shielded (D.ready x) (D.ready y) g := by
    constructor
    · intro j h
      have hj : j ∈ D.labels := by
        by_contra hn
        exact h (D.same _ _ (hv _ hn))
      exact fun _ f => D.fixed x _ (mem_union_left _ (mem_union_left _
        (mem_biUnion.mpr ⟨j,hj,f⟩)))
    intro r hr hl h
    have ht := hs _ hl (by rw [D.live hr,D.live hr];exact h)
    exact fun _ f => D.fixed x _ (mem_union_left _ (mem_union_right _
      (mem_biUnion.mpr ⟨r,ht,f⟩)))
  obtain ⟨w,hw,hn⟩ := R.honest (D.promised x) (D.promised y) hu hg hp he
  cases w with
  | input j => exact hn (D.same _ _ (ha _ (mem_filter.mpr ⟨hg,hw⟩)))
  | gate r =>
    have hr := (R.prior _ _ hw).1
    have h := hh _ (mem_filter.mpr ⟨hg,hw⟩)
    rw [D.live hr,D.live hr] at h
    exact hn h

def shared (j : Fin n) := ∃ g ∈ B, ∃ h ∈ B, g ≠ h ∧ D.label g = j ∧ D.label h = j

lemma shared_gate (hj : D.shared j) (e : g ∈ R.readers (.input j)) : g ∈ B ∧ D.label g = j := by
  obtain ⟨r,hr,h,hh,ne,rfl',rfl⟩ := hj
  rcases D.limit r hr h hh ne rfl' g (rfl'.symm ▸ e) with rfl|rfl
  · exact ⟨hr,rfl'⟩
  exact ⟨hh,rfl⟩

lemma mate (_hg : g ∈ B) (hs : D.shared (D.label g)) :
    ∃ h ∈ B, g ≠ h ∧ D.label g = D.label h := by
  obtain ⟨r,hr,h,hh,ne,er,eh⟩ := hs
  by_cases e : g = r
  · exact ⟨h,hh,by omega,eh.symm⟩
  exact ⟨r,hr,e,er.symm⟩

lemma mate_unique (hg : g ∈ B) (hh : h ∈ B) (ne : g ≠ h) (e : D.label g = D.label h)
    (hr : r ∈ B) (nr : g ≠ r) (er : D.label g = D.label r) : h = r :=
  ((D.limit g hg h hh ne e r (er.symm ▸ (D.pair _ hr).left)).resolve_left nr.symm).symm

/-- Agreement includes a prescribed value at the earlier of two
shared readers. This permits the second reader to adjust the control. -/
def good (x y : BitString n) (g : Fin C.size) :=
  (g ∈ P → D.gate g x ≤ D.gate g y) ∧
  (g ∉ P → D.gate g x = D.gate g y) ∧
  (g ∈ B → ∀ h ∈ B, g < h → D.label g = D.label h →
    D.gate g x = required (D.bit g) (D.bit h) (D.inbound g x) (D.inbound g y))

def upto (x y : BitString n) (k : ℕ) :=
  ∀ g : Fin C.size, g.val < k → D.good x y g

lemma barrier_mono (hu : D.upto x y g.val) (hg : g ∈ B) :
    D.inbound g x ≤ D.inbound g y :=
  (hu _ (exit_lt (D.pair _ hg).right)).1 (D.inside _ hg)

end Prepared

end Frame
end QGCT.Quantum.Residual
