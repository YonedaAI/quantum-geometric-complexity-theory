module

public import QGCT.Cycles.SatOrientationCarrier

/-!
# A second canonical family disjoint from both prescribed negative sets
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

variable {f g z : List Bool → List Bool} {i j : List Bool → Bool}

def host (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :=
  padding ++ carrier b f y

def inverse (b : ℕ) (x : List Bool) := readStamp b (x.drop padding.length)

def live (b : ℕ) (f : List Bool → List Bool) (x : List Bool) :=
  x == host b f (inverse b x)

theorem host_time (b : ℕ) (hf : PolyMap f) : PolyMap (host b f) :=
  ComputableInPolyTime.bitsAppend (.const _) (carrier_time b hf)

theorem inverse_time (b : ℕ) : PolyMap (inverse b) :=
  (readStamp_time b).comp (ComputableInPolyTime.bitsDropWithInput .id' (.const _))

theorem live_time (b : ℕ) (hf : PolyMap f) : Legal (live b f) :=
  ComputableInPolyTime.id'.beq ((host_time b hf).comp (inverse_time b))

theorem inverse_host (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    inverse b (host b f y) = y := by
  rw [inverse,host,List.drop_append_length,read_carrier]

theorem live_host (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    live b f (host b f y) = true := by simp [live,inverse_host]

theorem live_iff (b : ℕ) (f : List Bool → List Bool) (x : List Bool) :
    live b f x = true ↔ x ∈ Set.range (host b f) := by
  rw [live,beq_iff_eq]
  refine ⟨fun h => ⟨_,h.symm⟩,?_⟩
  rintro ⟨y,rfl⟩
  rw [inverse_host]

theorem host_mem (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    host b f y ∈ sat.language ↔ f y ∈ sat.language :=
  (padded_mem _).trans (carrier_mem ..)

theorem host_live_input (b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    emptyClause (host b f y) = false := by
  have hn := (Bool.eq_false_iff.mp (carrier_no_empty b f y))
  rw [ne_eq,emptyClause_iff] at hn
  rw [Bool.eq_false_iff,ne_eq,emptyClause_iff,host,pad_decode]
  simp [tautology,hn]

theorem live_marked (b : ℕ) (f : List Bool → List Bool) (u v : List Bool) :
    live b f (u ++ marker ++ v) = false := by
  rw [Bool.eq_false_iff,ne_eq,live_iff]
  rintro ⟨y,he⟩
  have h := host_live_input b f y
  rw [he,emptyClause_marked] at h
  contradiction

theorem live_stamp (a b : ℕ) (f : List Bool → List Bool) (y : List Bool) :
    live a f (stamp b y) = false := by
  rw [Bool.eq_false_iff,ne_eq,live_iff]
  rintro ⟨z,he⟩
  exact Anchor.padded_blank _ _ he

def together (b : ℕ) (f : List Bool → List Bool) (i j : List Bool → Bool) (x : List Bool) :=
  live b f x || protect b i j x

theorem together_time (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j) :
    Legal (together b f i j) :=
  ComputableInPolyTime.bool_or.comp ((live_time b hf).prod (protect_time b hi hj))

def planted (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j) :=
  preserve (together_time b hf hi hj) (max 100 b)

theorem planted_keeps (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j) :
    Keeps (live b f) b (planted b hf hi hj) := by
  have h := preserved (together_time b hf hi hj) b
  exact ⟨h.length,fun x hx => h.promise x (by simp [together,hx]),
    h.single,h.first,h.pairs,h.orbit⟩

theorem planted_host (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j)
    (y : List Bool) : host b f y ∈ (planted b hf hi hj).language ↔ f y ∈ sat.language := by
  have h := planted_keeps b hf hi hj
  exact (fixed_extends sat_length h.length h.promise _ (live_host ..)).trans (host_mem ..)

theorem planted_off (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j)
    {x : List Bool} (hx : live b f x = false) :
    x ∈ (planted b hf hi hj).language ↔ x ∈ (substitute b hi hj).language := by
  rw [planted,substitute,preserve,preserve,adjusted_mem sat_length,adjusted_mem sat_length,
    cover,cover,together,hx,Bool.false_or]

theorem planted_stamp (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j)
    (y : List Bool) : stamp b y ∈ (planted b hf hi hj).language ↔ i y = true :=
  (planted_off b hf hi hj (live_stamp ..)).trans (canonical_answer ..)

theorem planted_off_rows (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j)
    {x : List Bool} (hx : live b f x = false) (w : List Bool) :
    (planted b hf hi hj).check (x,w) = (substitute b hi hj).check (x,w) := by
  rw [planted,substitute,preserve,preserve,adjust_check,adjust_check,change,change,
    cover,cover,together,hx,Bool.false_or]

theorem planted_marked (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j)
    (u v : List Bool) (hl : max 100 b < (u ++ marker ++ v).length) :
    u ++ marker ++ v ∈ (planted b hf hi hj).language ↔ j (u ++ marker ++ v) = true :=
  (planted_off b hf hi hj (live_marked ..)).trans (raw_answer _ _ _ _ _ hl)

theorem tracks_of_marked {b : ℕ} {E : Set (List Bool)}
    (h : ∀ u v : List Bool, max 100 b < (u ++ marker ++ v).length →
      (u ++ marker ++ v ∈ D.language ↔ u ++ marker ++ v ∈ E)) : Tracks D E b := by
  intro n hn
  have ht : mistakes D E n ⊆ clear n := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨u,v,hv⟩
    apply (mem_filter.mp hx).2
    rw [hv]
    exact h u v (by rw [← hv,List.length_ofFn]; exact hn)
  apply (card_le_card ht).trans
  have hc := clear_bound (n/16) (n%16)
  rw [show 16*(n/16)+n%16=n by omega] at hc
  exact hc

theorem planted_tracks (b : ℕ) (hf : PolyMap f) (hi : Legal i) (hj : Legal j)
    {E : Set (List Bool)} (he : ∀ x, x ∈ E ↔ j x = true) :
    Tracks (planted b hf hi hj) E b :=
  tracks_of_marked fun u v h => (planted_marked _ _ _ _ u v h).trans (he _).symm

end Orientation

end PrefixGeometry

end QGCT.Cycles
