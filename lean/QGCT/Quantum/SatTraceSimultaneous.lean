module

public import QGCT.Quantum.SatTraceDivergence

/-!
# One exceptional set for every partition and every low-dimensional test
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.SatTrace

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Logic.PL
open QGCT.BooleanSemantics QGCT.Quantum.Universal

open scoped Classical

variable {n k d m : ℕ} {p : Program signature n k}

variable {S T U : Block n k} {s t : Signs n k} {x y : BitString n}
    {X : Finset (BitString n)} {I : Type}

variable {K : Type} [Field K] {A : Type} [Fintype A]

def nonzero (f : A → K) := univ.filter fun x => f x ≠ 0

def exceptional (V : Submodule K (A → K)) (q : ℕ) :=
  univ.filter fun x => ∃ f ∈ V, (nonzero f).card ≤ q ∧ f x ≠ 0

/-- A single exceptional set works simultaneously for all vectors in V.
Choose a basis from the small-support vectors and take their support union. -/
theorem exceptional_bound (V : Submodule K (A → K)) (q : ℕ) :
    (exceptional V q).card ≤ Module.finrank K V * q := by
  let W : Set (A → K) := {f | f ∈ V ∧ (nonzero f).card ≤ q}
  obtain ⟨T,ht,hc,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K W
  have hp : T.card ≤ Module.finrank K V := by
    rw [hc]
    exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ h => h.1)
  have hs : exceptional V q ⊆ T.biUnion nonzero := by
    intro x hx
    obtain ⟨f,hf,hl,hn⟩ := (mem_filter.mp hx).2
    by_contra h
    let π : (A → K) →ₗ[K] K := LinearMap.proj x
    have hi : Submodule.span K (T : Set (A → K)) ≤ LinearMap.ker π := by
      apply Submodule.span_le.mpr
      intro g hg
      change g x = 0
      exact by_contra fun e => h (mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
    rw [he] at hi
    exact hn (hi (Submodule.subset_span (show f ∈ W from ⟨hf,hl⟩)))
  refine ((card_le_card hs).trans card_biUnion_le).trans (le_trans ?_ (Nat.mul_le_mul_right _ hp))
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hu => (ht hu).2

lemma many_support {V : Submodule K (A → K)} {q : ℕ} {a : A}
    (ha : a ∉ exceptional V q) {f : A → K} (hf : f ∈ V) (hne : f a ≠ 0) :
    q < (nonzero f).card := by
  by_contra! h
  exact ha (mem_filter.mpr ⟨mem_univ _,f,hf,h,hne⟩)

def crossing (p : Program signature n k) (S : Block n k) (x : BitString n) :=
  univ.filter fun y => Accepts p (mix S (trace p y) (trace p x))

lemma crossing_card (h : Overlap p) (b : Balanced d S) (x : BitString n) :
    (crossing p S x).card ≤ 2^(n-d) := by
  obtain ⟨T,hT,he⟩ := rigid h S
  have ht : d ≤ mass T := hT.elim (fun e => e.symm ▸ b.1) (fun e => e.symm ▸ b.2)
  refine (fixed_bound (T:=T) (p:=p) ?_).trans
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left ht n))
  intro y hy z hz w hw
  exact (he y x (mem_filter.mp hy).2 w hw).trans (he z x (mem_filter.mp hz).2 w hw).symm

/-- For a single x, this holds for every partition, even one selected after
the vector f. There is no union bound over the possible partitions. -/
theorem simultaneous (h : Overlap p) (b : Balanced d S)
    {V : Submodule K (BitString n → K)} {f : BitString n → K} {q : ℕ}
    (hx : x ∉ exceptional V q) (hf : f ∈ V) (hne : f x ≠ 0) :
    q < ((nonzero f) \ crossing p S x).card + 2^(n-d) := by
  have he := many_support hx hf hne
  have hs := le_card_sdiff (crossing p S x) (nonzero f)
  have hb := crossing_card h b x
  omega

end QGCT.Quantum.SatTrace
