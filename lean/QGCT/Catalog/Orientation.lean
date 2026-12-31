module

public import QGCT.Catalog.Conjugate

/-!
# A fixed language and the orientation of its prices

For every language, independently of any complexity assumption, two
sequences of diagrams isomorphic by coordinate permutations give a
zero price profile and a profile capturing nonuniform polynomial size.
Both have the exact full-menu widths of real circuits at all large lengths.
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace QGCT.Catalog

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

variable {m r k : ℕ}

namespace Auxiliary

open Tail Cslib.Complexity Cslib.Encoding

/-- The orientation is forgotten separately at each input length. -/
def Isomorphic (p q : Prices) := ∀ m, Conjugate (p m) (q m)

/-- Every length, including arity zero, has a uniform quadratic overhead. -/
def Detects (q : Prices) (L : Language Bool) :=
  ∀ m, complexity interpretation (single (L.slice m)) ≤ m * slicePrice q L m + overhead m

theorem Detects.polynomial {q : Prices} {L : Language Bool} (h : Detects q L) :
    PolynomiallyBounded (slicePrice q L) ↔ L ∈ PPolyOn encBits := by
  refine ⟨fun hp => ?_,fun hL => price_polynomial_of_PPoly hL q⟩
  rw [mem_PPolyOn_encBits_iff,mem_PPoly]
  have ht : PolynomiallyBounded (fun m => m * slicePrice q L m + overhead m) := by
    unfold overhead
    fun_prop
  exact ht.mono_of_le h

/-- A single extra wire at each length, capped and extended to the
common tail as before. -/
def extras (g : (n : ℕ) → BooleanFunction n) := Tail.family (fun n => price (g n))

theorem extras_singleton (g : (n : ℕ) → BooleanFunction n) (f : BooleanFunction m) :
    (extras g m).value {f} = (price (g m)).value {f} :=
  preserve_single _ _

theorem extras_common (g : (n : ℕ) → BooleanFunction n) : Common (extras g) :=
  common_family _

theorem extras_isomorphic (g : (n : ℕ) → BooleanFunction n)
    (σ : (n : ℕ) → Equiv.Perm (Fin n)) :
    Isomorphic (extras g) (extras (fun n => rename (σ n) (g n))) :=
  fun m => (renamed (g m) (σ m)).family

theorem zero_profile (L : Language Bool) : slicePrice (extras L.slice) L = fun _ => 0 :=
  funext fun _ => (extras_singleton _ _).trans (price_zero _)

/-- The second sequence differs only by renaming the extra input function. -/
theorem detecting_renaming (L : Language Bool) :
    ∃ σ : (n : ℕ) → Equiv.Perm (Fin n),
      Detects (extras (fun n => rename (σ n) (L.slice n))) L := by
  choose σ hσ using fun m => some_renaming (L.slice m)
  refine ⟨σ,fun m => ?_⟩
  rw [slicePrice,extras_singleton]
  exact hσ m

/-- No change of language or encoding and no padding is required. -/
theorem fixed_language (L : Language Bool) :
    ∃ p q : Prices, Common p ∧ Common q ∧ Isomorphic p q ∧
      slicePrice p L = (fun _ => 0) ∧ Detects q L ∧
      (PolynomiallyBounded (slicePrice q L) ↔ L ∈ PPolyOn encBits) := by
  obtain ⟨σ,hσ⟩ := detecting_renaming L
  exact ⟨_,_,extras_common _,extras_common _,extras_isomorphic L.slice σ,
    zero_profile L,hσ,hσ.polynomial⟩

/-- The two sequences agree on whether polynomial size holds exactly
when this language already has polynomial-size circuits. -/
theorem PPoly_iff_invariant (L : Language Bool) :
    L ∈ PPolyOn encBits ↔
      ∀ p q : Prices, Common p → Common q → Isomorphic p q →
        (PolynomiallyBounded (slicePrice p L) ↔ PolynomiallyBounded (slicePrice q L)) := by
  constructor
  · intro h p q _ _ _
    exact iff_of_true (price_polynomial_of_PPoly h p) (price_polynomial_of_PPoly h q)
  intro h
  obtain ⟨p,q,hp,hq,hi,hz,_,he⟩ := fixed_language L
  apply he.mp
  apply (h p q hp hq hi).mp
  rw [hz]
  fun_prop

/-- A price separation for NP is equivalent to such a separation inside
one input-renaming orbit with common global data. -/
theorem separation_iff : PriceSeparation ↔
    ∃ (L : Language Bool) (p q : Prices), L ∈ NP encBits ∧ Common p ∧ Common q ∧
      Isomorphic p q ∧ slicePrice p L = (fun _ => 0) ∧ Detects q L ∧
      ¬ PolynomiallyBounded (slicePrice q L) := by
  constructor
  · rintro ⟨L,r,hL,hr⟩
    obtain ⟨p,q,hp,hq,hi,hz,hd,he⟩ := fixed_language L
    exact ⟨L,p,q,hL,hp,hq,hi,hz,hd,fun h => hr (price_polynomial_of_PPoly (he.mp h) r)⟩
  rintro ⟨L,_,q,hL,_,_,_,_,_,h⟩
  exact ⟨L,q,hL,h⟩

end Auxiliary

end QGCT.Catalog
