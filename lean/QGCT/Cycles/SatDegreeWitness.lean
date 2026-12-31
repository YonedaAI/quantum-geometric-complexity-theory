module

public import QGCT.Cycles.SatStitched

/-!
# Fixed-degree obstructions in the actual SAT arithmetic comparison classes
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace PrefixGeometry
open Cslib Cslib.Encoding Cslib.Complexity Cslib.Circuits.Boolean
open Turing.MultiTapeTM QGCT.Prefix

open Switching Switching.Profiles

variable {n r : ℕ}

namespace Degree

open Cslib.Complexity.UniformDiagonalization
open _root_.Turing Turing.MultiTapeTM.Universal

variable {d m : ℕ} {A B D : Description}

theorem actual_fixed (hm : 4 ≤ m) (r d : ℕ) :
    ∃ D : Description, Fixed actual D m r d :=
  fixed actual sat_length rival_length hm r d

theorem nearby_fixed (hm : 4 ≤ m) (r d : ℕ) :
    ∃ D : Description, Fixed nearby D m r d :=
  fixed nearby sat_length rfl hm r d

theorem padded_complete (h : ∀ x, padding ++ x ∈ D.language ↔ x ∈ sat.language) :
    NPComplete encBits D.language := by
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  exact ⟨D.in_NP,hc.2.trans ⟨fun x => padding ++ x,by fun_prop,fun x => (h x).symm⟩⟩

theorem Fixed.actual_complete (h : Fixed actual D m r d) : NPComplete encBits D.language := by
  obtain ⟨v,_,hv,_⟩ := h.slices
  have hc : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  refine ⟨D.in_NP,hc.2.trans ?_⟩
  exact (show PolyTimeReducible encBits encBits sat.language D.language by
    rw [hv]; exact original_reduction v)

theorem Fixed.actual_subset (h : Fixed actual D m r d) :
    ∀ x, x ∈ D.language → x ∈ sat.language := by
  obtain ⟨v,_,hv,_⟩ := h.slices
  rw [hv,split_selected]
  exact fun _ hx => hx.1

theorem Fixed.nearby_complete (h : Fixed nearby D m r d) : NPComplete encBits D.language := by
  obtain ⟨v,_,hv,_⟩ := h.slices
  apply padded_complete
  intro x
  rw [hv,← padded_mem]
  change padding ++ x ∈ (pick sat (extra false) (v (padding ++ x).length)).language ↔ _
  cases v (padding ++ x).length
  · rfl
  exact padded_trio (some false) x

theorem Fixed.nearby_superset (h : Fixed nearby D m r d) :
    ∀ x, x ∈ sat.language → x ∈ D.language := by
  obtain ⟨v,_,hv,_⟩ := h.slices
  rw [hv]
  intro x hx
  change x ∈ (pick sat (extra false) (v x.length)).language
  cases v x.length
  · exact hx
  exact (extra_iff _ x).mpr (Or.inr hx)

open QGCT.Langlands.Arithmetic

theorem Fixed.nearby_edit (h : Fixed nearby D m r d) (n : ℕ) :
    tableDistance (whole sat n) (whole D n) ≤ 1 := by
  obtain ⟨v,_,_,hr,_⟩ := h.slices
  unfold whole
  rw [hr]
  cases v n
  · exact trio_distance none n
  exact trio_distance (some false) n

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem Fixed.actual_hidden (hf : Fixed actual D m r d) {S : Finset (Fin n)}
    (hs : S.card < n/2-1) :
    SimultaneousFrob h s (readout (rows sat n)) (readout (rows D n)) (insertNone S) := by
  obtain ⟨v,_,_,hr,_⟩ := hf.slices
  rw [hr]
  exact selector_hidden h s v hs

theorem Fixed.nearby_bound (hf : Fixed nearby D m r d) (S : Finset (Fin n ⊕ Fin n)) :
    ‖coeff 1 (inputL h s (whole sat n) S) - coeff 1 (inputL h t (whole D n) S)‖ ≤
      2 * (Nat.card k : ℝ) :=
  (radius_iff h s t _ _).mpr (hf.nearby_edit n) S

theorem marked_pair (hm : 4 ≤ m) (r d : ℕ) :
    ∃ D E : Description, Fixed actual D m r d ∧ Fixed nearby E m r d ∧
      NPComplete encBits D.language ∧ NPComplete encBits E.language ∧
      (∀ n, ∀ S : Finset (Fin n), S.card < n/2-1 →
        SimultaneousFrob h s (readout (rows sat n)) (readout (rows D n)) (insertNone S)) ∧
      ∀ n, ∀ S : Finset (Fin n ⊕ Fin n),
        ‖coeff 1 (inputL h s (whole sat n) S) - coeff 1 (inputL h t (whole E n) S)‖ ≤
          2 * (Nat.card k : ℝ) := by
  obtain ⟨D,hD⟩ := actual_fixed hm r d
  obtain ⟨E,hE⟩ := nearby_fixed hm r d
  exact ⟨D,E,hD,hE,hD.actual_complete,hE.nearby_complete,
    fun _ _ hs => hD.actual_hidden h s hs,fun _ S => hE.nearby_bound h s t S⟩

end Degree

end PrefixGeometry

end QGCT.Cycles
