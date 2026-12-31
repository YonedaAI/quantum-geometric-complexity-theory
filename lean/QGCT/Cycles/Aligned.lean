module

public import QGCT.Cycles.Squeeze
public import QGCT.Cycles.RowLower

/-!
# Rows matching at full visibility carry no information about the minimum
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Trim

variable {I J L K : Type*}

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable [Fintype I] [DecidableEq I] [Field K] {r : ℕ}

def forget (P : BinaryPool α (Option I) J) : BinaryPool α I J where
  F i := P.F (some i)
  G i := P.G (some i)
  left a i := P.left a (some i)
  right a i := P.right a (some i)

def Affordable (K : Type*) [Field K] (P : BinaryPool α I J) (S : Set α) (r : ℕ) :=
  ∃ s∈ranks K P S, s≤r

def Aligned (P : BinaryPool α I J) (i : I) :=
  P.source Set.univ i=P.target Set.univ i

variable {P : BinaryPool α (Option I) J}

omit [Fintype I] [DecidableEq I] in
theorem extend_support (h : Aligned P none) {B : Matrix I I K}
    (hb : LabelSupport ((forget P).source S) ((forget P).target S) B) :
    LabelSupport (P.source S) (P.target S) (extend B) := by
  rintro (_|i) (_|j) hz
  · exact Marking.target_of_full h S
  · exact (hz rfl).elim
  · exact (hz rfl).elim
  exact hb i j hz

omit [Fintype I] [DecidableEq I] in
theorem squeeze_support (h : Aligned P none) {A : Matrix (Option I) (Option I) K}
    (ha : LabelSupport (P.source S) (P.target S) A) (d : K) :
    LabelSupport ((forget P).source S) ((forget P).target S) (squeeze A d) := by
  intro i j hz
  by_cases h₁ : A (some i) (some j)=0
  · have h₂ : A (some i) none≠0 := fun he => hz (by simp [squeeze,h₁,he])
    have h₃ : A none (some j)≠0 := fun he => hz (by simp [squeeze,h₁,he])
    exact (ha none (some j) h₃).trans
      ((Marking.target_of_full h S).symm.trans (ha (some i) none h₂))
  exact ha _ _ h₁

theorem forget_iff (h : Aligned P none) :
    Affordable K (forget P) S r ↔ Affordable K P S r := by
  constructor
  · rintro ⟨s,⟨B,hb,rfl⟩,hs⟩
    have he := extend_unit B.isUnit
    exact ⟨_,⟨he.unit,extend_support h hb,rfl⟩,(extend_rank B.val).trans hs⟩
  rintro ⟨s,⟨A,ha,rfl⟩,hs⟩
  obtain ⟨d,hu⟩ := squeeze_unit A.isUnit
  exact ⟨_,⟨hu.unit,squeeze_support h ha d,rfl⟩,(squeeze_rank A.val d).trans hs⟩

variable {Q : BinaryPool α I J}

def omitRow (Q : BinaryPool α I J) (i : I) :=
  forget (Q.reindex (Equiv.optionSubtypeNe i))

theorem omit_iff {i : I} (h : Aligned Q i) :
    Affordable K (omitRow Q i) S r ↔ Affordable K Q S r := by
  rw [omitRow,forget_iff (show Aligned (Q.reindex (Equiv.optionSubtypeNe i)) none from h)]
  simp only [Affordable,Contract.reindex_iff]

theorem minimum_of_affordable [Fintype L] [DecidableEq L] {D : BinaryPool α L J}
    (he : ∀ s, Affordable K Q S s ↔ Affordable K D S s)
    (h : IsLeast (ranks K Q S) r) : IsLeast (ranks K D S) r := by
  have hl (s) (hs : s∈ranks K D S) : r≤s := by
    obtain ⟨t,ht,he⟩ := (he s).mpr ⟨s,hs,le_rfl⟩
    exact (h.2 ht).trans he
  obtain ⟨s,hs,ht⟩ := (he r).mp ⟨r,h.1,le_rfl⟩
  exact ⟨(le_antisymm ht (hl _ hs)) ▸ hs,hl⟩

end Trim

end Switching

end QGCT.Cycles
