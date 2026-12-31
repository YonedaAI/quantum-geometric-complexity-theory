module

public import QGCT.Cycles.SatOrientationClass

/-!
# An exact polynomial restriction test inside the fixed SAT correlation class

Every profile-equivalent description has a polynomial extension on the
whole SAT-negative set. A single family of canonical negative formulas
realizes precisely all polynomial languages as inverse images.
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

variable {E L : Set (List Bool)}

def Tracks (D : Description) (E : Set (List Bool)) (b : ℕ) :=
  ∀ n, max 100 b < n → (mistakes D E n).card ≤ (2^16-1)^(n/16) * 2^(n%16)

theorem negative_rows (h : ∀ n, Relates sat D n) (hd : D.length = Polynomial.X)
    {x : List Bool} (hx : x ∉ sat.language) :
    x ∈ D.language ↔ baseBit D x = true := by
  have he : x ∈ D.language ↔ x ∈ mixedRows sat ∨ x ∈ chosen D := by
    rw [language_split hd,Relates.mixed_eq h]
  exact he.trans (or_iff_right (zero_reject hx))

theorem negative_extension (h : ∀ n, Relates sat D n) (hd : D.length = Polynomial.X) :
    ∃ L ∈ P encBits, ∀ x, x ∉ sat.language → (x ∈ D.language ↔ x ∈ L) :=
  ⟨_,chosen_poly D,fun _ hx => negative_rows h hd hx⟩

theorem negative_pull (h : ∀ n, Relates sat D n) (hd : D.length = Polynomial.X)
    {F : List Bool → List Bool} (hf : ComputableInPolyTime F encBits encBits)
    (hn : ∀ y, F y ∉ sat.language) :
    (F ⁻¹' (D.language : Set (List Bool))) ∈ P encBits :=
  ⟨_,(baseBit_time D).comp hf,fun y => negative_rows h hd (hn y)⟩

theorem dense_lift (b : ℕ) (hL : L ∈ P encBits) (hE : E ∈ P encBits) :
    ∃ D : Description, Bounded D ∧ Keeps (fun _ => false) b D ∧ Tracks D E b ∧
      stamp b ⁻¹' (D.language : Set (List Bool)) = L := by
  obtain ⟨f,hf,he⟩ := hL
  obtain ⟨g,hg,hg'⟩ := hE
  exact ⟨substitute b hf hg,(substitute_fixed ..).1,(substitute_fixed ..).2,
    fun _ hn => mistakes_bound b hf hg hg' hn,
    Set.ext fun x => (canonical_answer b hf hg x).trans (he x).symm⟩

theorem stamp_poly_iff (b : ℕ) (hE : E ∈ P encBits) :
    L ∈ P encBits ↔ ∃ D : Description, Bounded D ∧
      Keeps (fun _ => false) b D ∧ Tracks D E b ∧ stamp b ⁻¹' (D.language : Set (List Bool)) = L := by
  refine ⟨fun hL => dense_lift b hL hE,?_⟩
  rintro ⟨D,_,g,_,rfl⟩
  exact negative_pull g.pairs.relates g.length (stamp_time b) (stamp_no b)

theorem every_degree (b d : ℕ) (hE : E ∈ P encBits) :
    ∃ D : Description, Bounded D ∧ Keeps (fun _ => false) b D ∧ Tracks D E b ∧
      ∀ L ∈ DTIME encBits (· ^ d), ¬ ∀ x, (stamp b x ∈ L ↔ stamp b x ∈ D.language) := by
  obtain ⟨e,he,ht⟩ := QGCT.Catalog.Split.Tag.uniform_reduction (stamp_time b) d
  obtain ⟨L,hL,hn⟩ := Set.exists_of_ssubset (DTIME_pow_ssubset_DTIME_pow he
    (Nat.lt_succ_self e))
  have hp : L ∈ P encBits := mem_P_iff_exists_mem_DTIME.mpr ⟨_,hL⟩
  obtain ⟨D,hb,hk,hg,hc⟩ := dense_lift b hp hE
  refine ⟨D,hb,hk,hg,fun A hA h => ?_⟩
  have heq : stamp b ⁻¹' A = L := (Set.ext h).trans hc
  exact hn (heq ▸ ht A hA)

open FiniteField PowerSeries QGCT.Langlands QGCT.Langlands.Arithmetic

variable {k : Type*} [Field k] [Fintype k] {p : ℕ} [Fact p.Prime] [CharP k p]
    {a : ℕ} [NeZero a] {H : Subgroup (Gal(Extension k p a / k))}
    [Fintype (Gal(Extension k p a / k) ⧸ H)] [DecidableEq (Gal(Extension k p a / k) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H)


theorem preimage_criterion (b : ℕ) (hE : E ∈ P encBits) :
    L ∈ P encBits ↔ ∃ D : Description, D.length = Polynomial.X ∧
      (∀ n, ∀ J T U : Finset (Fin n),
        correlation h s sat J T U = correlation h t D J T U) ∧
      Tracks D E b ∧ stamp b ⁻¹' (D.language : Set (List Bool)) = L := by
  constructor
  · intro hL
    obtain ⟨D,_,g,hg,he⟩ := dense_lift b hL hE
    exact ⟨D,g.length,fun _ => g.pairs.correlation_eq h s t,hg,he⟩
  rintro ⟨D,hd,g,_,rfl⟩
  exact negative_pull (fun n => (correlation_iff h s t sat D n).mp (g n)) hd
    (stamp_time b) (stamp_no b)

end Orientation

end PrefixGeometry

end QGCT.Cycles
