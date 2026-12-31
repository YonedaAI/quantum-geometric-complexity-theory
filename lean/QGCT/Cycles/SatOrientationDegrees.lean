module

public import QGCT.Cycles.SatOrientationHost

/-!
# Every nontrivial NP many-one degree occurs inside the same SAT data

The canonical promise, the behavior on a separate negative family and
accuracy against an arbitrary polynomial language are simultaneous.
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

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

variable {L E G : Set (List Bool)} {f : List Bool → List Bool} {i j : List Bool → Bool}

/-- Mutual ordinary polynomial-time many-one reducibility. -/
def SameDegree (L E : Set (List Bool)) :=
  PolyTimeReducible encBits encBits L E ∧ PolyTimeReducible encBits encBits E L

def Both (L : Set (List Bool)) := (∃ y, y ∈ L) ∧ (∃ z, z ∉ L)

theorem Keeps.both {b : ℕ} (g : Keeps R b D) : Both D.language := by
  constructor
  · refine ⟨[],(D.accepts _).mpr ⟨[],by rw [g.length,Polynomial.eval_X],?_⟩⟩
    exact (g.first [] (Nat.zero_le _) []).trans empty_sat
  refine ⟨[false],?_⟩
  have hh : cnfDecoder.decode [false] = [[]] := by
    change (frames [false]).map (Decoder.list literalDecoder).decode = _
    rw [unit_frame]
    change [(frames []).map _] = _
    rw [frames_nil]
    rfl
  have hs : QGCT.Catalog.Split.Singletons (cnfDecoder.decode [false]) := by
    rw [hh]
    simp [QGCT.Catalog.Split.Singletons]
  change [false] ∉ D.language
  rw [Description.accepts]
  rintro ⟨w,_,he⟩
  have hn := rejected (empty_frame []) w
  rw [g.single _ hs,hn] at he
  contradiction

theorem Both.push (h : Both E) (g : PolyTimeReducible encBits encBits E L) : Both L := by
  obtain ⟨⟨y,hy⟩,⟨z,hz⟩⟩ := h
  obtain ⟨f,_,hf⟩ := g
  exact ⟨⟨f y,(hf _).mp hy⟩,⟨f z,mt (hf _).mpr hz⟩⟩

theorem planted_degree (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j)
    (hL : ∀ y, y ∈ L ↔ f y ∈ sat.language) (h : Both L) :
    SameDegree L (planted b hf hi hj).language := by
  constructor
  · exact ⟨host b f,host_time b hf,fun y =>
      (hL y).trans (planted_host b hf hi hj y).symm⟩
  obtain ⟨⟨y,hy⟩,⟨z,hz⟩⟩ := h
  have hp := (bounded_iff _).mp (substitute_fixed b hi hj).1
  obtain ⟨a,ha,he⟩ := hp
  let g (x : List Bool) := if live b f x then inverse b x else if a x then y else z
  have hg : PolyMap g := (live_time b hf).ite' (inverse_time b) (ha.ite' (.const _) (.const _))
  refine ⟨g,hg,fun x => ?_⟩
  change x ∈ (planted b hf hi hj).language ↔ g x ∈ L
  by_cases hx : live b f x = true
  · obtain ⟨u,rfl⟩ := (live_iff ..).mp hx
    unfold g
    rw [ite_eq_left hx,inverse_host,planted_host,hL]
  rw [planted_off _ _ _ _ (Bool.eq_false_iff.mpr hx)]
  unfold g
  rw [ite_eq_right hx]
  refine (he x).trans ?_
  cases a x <;> simp [hy,hz]

structure Realizes (b : ℕ) (D : Description) (L E G : Set (List Bool)) : Prop where
  keeps : Keeps (fun _ => false) b D
  degree : SameDegree L D.language
  prescribed : stamp b ⁻¹' (D.language : Set (List Bool)) = E
  tracks : Tracks D G b
  canonical : ∃ f : List Bool → List Bool, PolyMap f ∧
    (∀ y, y ∈ L ↔ host b f y ∈ sat.language) ∧ Fixed sat D (live b f)

theorem all_degrees (b : ℕ) (hL : L ∈ NP encBits) (h : Both L)
    (hE : E ∈ P encBits) (hG : G ∈ P encBits) : ∃ D, Realizes b D L E G := by
  have hs : NPComplete encBits sat.language := by rw [sat_language]; exact complete
  obtain ⟨f,hf,hf'⟩ := hs.2.reduce hL
  obtain ⟨i,hi,he⟩ := hE
  obtain ⟨j,hj,hg⟩ := hG
  have hk := planted_keeps b hf hi hj
  refine ⟨planted b hf hi hj,
    ⟨hk.length,fun _ hx => (Bool.false_ne_true hx).elim,hk.single,hk.first,hk.pairs,hk.orbit⟩,
    planted_degree b hf hi hj hf' h,?_,planted_tracks b hf hi hj hg,
    ⟨f,hf,fun y => (hf' y).trans (host_mem b f y).symm,hk.promise⟩⟩
  exact Set.ext fun y => (planted_stamp b hf hi hj y).trans (he y).symm

theorem degrees_iff (b : ℕ) (hG : G ∈ P encBits) :
    (∃ D, Realizes b D L E G) ↔ L ∈ NP encBits ∧ Both L ∧ E ∈ P encBits := by
  constructor
  · rintro ⟨D,h⟩
    refine ⟨h.degree.1.mem_NP D.in_NP,h.keeps.both.push h.degree.2,?_⟩
    rw [← h.prescribed]
    exact negative_pull h.keeps.pairs.relates h.keeps.length (stamp_time b) (stamp_no b)
  exact fun ⟨hl,h,he⟩ => all_degrees b hl h he hG

end Orientation

end PrefixGeometry

end QGCT.Cycles
