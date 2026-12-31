module

public import QGCT.Gap.DirectInject

/-!
# Fixed values on rejection slices

A first carrier is fixed on a local setting if an unseen
future input can make its own input essential. This applies
to all early carriers on the local zero setting.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m k : ℕ} {V : Type}

variable {D : BitString n → Prop} {P : Scheme D} {x y z f : Wire n} {i j : Fin n}
  {s t a b : BitString n}

variable {I : Type} {e : I × Vertex ≃ Fin n}

def Fixed (e : I × Vertex ≃ Fin n) (u : I) (r : Row) (x : Wire n) : Prop :=
  ∀ a, readout e a = false → x (paint e u r a) = x (paint e u r (ground n))

theorem zero_read (e : I × Vertex ≃ Fin n) : readout e (ground n) = false := combined_zero _

theorem Along.paint {v : Vertex} {p q : Row} (h : Along v p q)
    (e : I × Vertex ≃ Fin n) (u : I) (a : BitString n) :
    Along (e (u,v)) (PairTests.paint e u p a) (PairTests.paint e u q a) := by
  intro l
  obtain ⟨⟨j,w⟩,rfl⟩ := e.surjective l
  by_cases he : j = u
  · subst j
    simp
    exact h w
  simp [he]

variable {C : Carriers P (readout e)} {u : I} {v w : Vertex} {p q : Row}

theorem fixed_live (C : Carriers P (readout e)) (ht : P.Trimmed (readout e))
    (h : seven p ≠ seven q) (hh : Along v p q) (u : I) :
    Fixed e u p (C.node (e (u,v))) := by
  intro a ha
  obtain ⟨ha',hpa⟩ := paint_witness ha u h hh
  obtain ⟨hb',hpb⟩ := paint_witness (zero_read e) u h hh
  have hr := C.path (e (u,v))
  exact hr.orient hpa hpb (hr.root ht hpa ha') (hr.root ht hpb hb') (by simp)

theorem Fixed.previous (h : Fixed e u q (C.node (e (u,v))))
    (ht : P.Used (readout e)) (hl : C.Later (e (u,v)) (e (u,w))) (hp : Along w p q) :
    Fixed e u p (C.node (e (u,v))) := by
  intro a ha
  rw [hl.ignores ht (hp.paint e u a),hl.ignores ht (hp.paint e u (ground n))]
  exact h a ha

theorem fixed_zero (ht : P.Used (readout e)) (hv : v ∈ earlySet C u) :
    Fixed e u (ground 7) (C.node (e (u,v))) := by
  obtain ⟨l,hl,hw⟩ := mem_earlySet.mp hv
  obtain ⟨⟨j,w⟩,rfl⟩ := e.surjective l
  obtain ⟨rfl,hg⟩ := (line_iff _ _ _ _ _).mp hl
  have he : seven (unit w) ≠ seven (pair v w) := by
    unfold Edge at hg
    rw [hg,seven_unit]; decide
  have hp : Along v (unit w) (pair v w) := by
    intro i hi
    by_contra hn
    exact hi (by simp [unit,pair,hn])
  exact (fixed_live C ht.toTrimmed he hp u).previous ht hw
    (by intro i hi; simpa [ground,unit] using hi)

/-- First carriers fixed by the local rejection slice. -/
def localForks (C : Carriers P (readout e)) (u : I) :=
  (earlySet C u).image (fun v => C.node (e (u,v)))

theorem local_count (C : Carriers P (readout e)) (ht : P.Used (readout e)) (u : I) :
    (localForks C u).card = (earlySet C u).card := by
  apply card_image_iff.mpr
  intro v hv w hw hh
  exact (Prod.mk.inj (e.injective ((mem_earlySet.mp hv).injective (mem_earlySet.mp hw) ht hh))).2

theorem local_forks (C : Carriers P (readout e)) (ht : P.Used (readout e)) (u : I) :
    localForks C u ⊆ P.forks := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  exact (mem_earlySet.mp hv).fork ht

theorem local_zero (C : Carriers P (readout e)) (ht : P.Used (readout e)) (u : I) :
    ∀ x ∈ localForks C u, Fixed e u (ground 7) x := by
  intro w hw
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
  exact fixed_zero ht hv
end QGCT.Gap.PairTests
