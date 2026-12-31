module

public import QGCT.Cuts.Disjoint
public import QGCT.Masking.NoiseBasis

/-!
# Signed projection probes on a Boolean subdomain
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

namespace QGCT.Cuts

open Locality

variable {n k : ℕ} {R A H U B M D : Finset (BitString n)} {x : BitString n}

def lit (j : Fin n) : BooleanFunction n := fun y => y j

def side (U : Finset (BitString n)) (x : BitString n) (j : Fin n) :=
  U.filter fun y => y j = x j

def axes (U : Finset (BitString n)) (x : BitString n) :=
  univ.image (side U x)

theorem axis_mem (U : Finset (BitString n)) (x : BitString n) (j : Fin n) :
    side U x j ∈ axes U x := mem_image_of_mem _ (mem_univ j)

theorem probes (hx : x ∈ U) : Probes U x (axes U x) := by
  refine ⟨hx,?_,?_⟩
  · rintro D hD
    obtain ⟨j,_,rfl⟩ := mem_image.mp hD
    exact ⟨filter_subset _ _,mem_filter.mpr ⟨hx,rfl⟩⟩
  intro y _ hy
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  exact ⟨_,axis_mem U x j,fun h => hj (mem_filter.mp h).2⟩

theorem choose_lit (hd : D ∈ axes U x) :
    ∃ q ∈ inputs n, ∀ y ∈ U, (y ∈ D ↔ q y = q x) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp hd
  exact ⟨lit j,⟨j,rfl⟩,fun y hy => by simp [side,hy,lit]⟩

def probe (U : Finset (BitString n)) (x : BitString n) (D : Finset (BitString n)) :
    BooleanFunction n :=
  if h : D ∈ axes U x then (choose_lit h).choose else fun _ => false

theorem probe_mem (hd : D ∈ axes U x) : probe U x D ∈ inputs n := by
  rw [probe,dite_eq_left hd]
  exact (choose_lit hd).choose_spec.1

theorem probe_iff (hd : D ∈ axes U x) {y : BitString n} (hy : y ∈ U) :
    y ∈ D ↔ probe U x D y = probe U x D x := by
  rw [probe,dite_eq_left hd]
  exact (choose_lit hd).choose_spec.2 y hy

theorem probe_inj (hx : x ∈ U) {E : Finset (BitString n)}
    (hd : D ∈ axes U x) (he : E ∈ axes U x)
    (h : ∀ y ∈ U, probe U x D y = probe U x E y) : D = E := by
  ext y
  by_cases hy : y ∈ U
  · rw [probe_iff hd hy,probe_iff he hy,h y hy,h x hx]
  simp [show y ∉ D from fun hz => hy (((probes hx).oriented D hd).1 hz),
    show y ∉ E from fun hz => hy (((probes hx).oriented E he).1 hz)]

end QGCT.Cuts
