module

public import QGCT.Masking.QueryTaggedEnsemble

/-!
# Uniform bounds over templates and almost all edit sets

We use one list of polynomial coefficients for two purposes. It
must meet the ordinary parity requirement everywhere. Among such
lists there is one whose restricted parity tests fail for only a
small prescribed fraction of the allowed edit sets.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments
open scoped Classical

namespace Coherent.Tagged.Restricted

variable {n k d q t : ℕ} {I : Type*} [Fintype I] {Z : Type*} [Fintype Z]

theorem rare [DecidableEq Z] (B : I → Finset Z) (hI : t*Fintype.card I ≤ 2^k)
    (h : ∀ i, 2^k * #(B i) ≤ Fintype.card Z) :
    t * #(univ.biUnion B) ≤ Fintype.card Z := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^k)
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_biUnion_le)).trans
  rw [mul_sum]
  apply (Nat.mul_le_mul_left t (sum_le_sum (fun i _ => h i))).trans
  rw [sum_const,card_univ,smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ hI

def Bounded (W : I → Finset (BitString n)) (d k : ℕ) (v : BooleanFunction n) :=
  ∀ x, ∀ S : Finset (BitString n), S.Nonempty → #S ≤ d →
    total (W x) S v ^ 2 ≤ 4*(#(W x):ℝ)*d*k

variable {K : Type*} [Field K] [Algebra (ZMod 2) K] [Fintype K] (b : BinaryBasis n K)
    (i : Fin n)

theorem few (W : I → Finset (BitString n)) (hd : 0 < d) (hk : 0 < k) (hq : 2*k*d ≤ q)
    (hi : t*(Fintype.card I * (2^n)^d) ≤ 2^k) :
    t * #{z : Fin q → K | ¬ Bounded W d k (Oscillation.table b i z)} ≤
      Fintype.card (Fin q → K) := by
  have : NeZero d := ⟨hd.ne'⟩
  let S (a : Fin d → BitString n) := univ.image a
  let B (x : I × (Fin d → BitString n)) := univ.filter fun z : Fin q → K =>
    4*(#(W x.1):ℝ)*#(S x.2)*k < total (W x.1) (S x.2) (Oscillation.table b i z)^2
  have hs (a) : #(S a) ≤ d := card_image_le.trans (by simp)
  have hl : t*Fintype.card (I × (Fin d → BitString n)) ≤ 2^k := by
    simpa [BitString] using hi
  apply le_trans _ (rare B hl (fun x => fixed_failure (W x.1) b i (univ_nonempty.image x.2)
    hk ((Nat.mul_le_mul_left _ (hs x.2)).trans hq)))
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  have hh := (mem_filter.mp hz).2
  unfold Bounded at hh
  push Not at hh
  obtain ⟨x,R,hr,hd',hu⟩ := hh
  obtain ⟨a,rfl⟩ := Oscillation.enumerate hr hd'
  refine mem_biUnion.mpr ⟨(x,a),mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  apply lt_of_le_of_lt _ hu
  dsimp only [S]
  gcongr

theorem regular (hd : 0 < d) (hq : 2*(n*d+1)*d ≤ q) :
    Fintype.card (Fin q → K) ≤
      2 * #{z : Fin q → K | Oscillation.Good d (Oscillation.table b i z)} := by
  let W := fun _ : Unit => (univ : Finset (BitString n))
  have hi : 2*(Fintype.card Unit * (2^n)^d) ≤ 2^(n*d+1) := by
    simp [← pow_mul,pow_succ']
  have he := few b i W hd (by omega) hq hi
  have hh (v : BooleanFunction n) (hv : Bounded W d (n*d+1) v) : Oscillation.Good d v := by
    intro S hs hS
    apply (hv () S hs hS).trans
    rw [show #(W ()) = 2^n by simp [W,BitString],Oscillation.mass]
    push_cast
    have hh : (d:ℝ)*((n:ℝ)*d+1) ≤ (d+1)*((n:ℝ)*(d+1)+1) := by gcongr <;> linarith
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^n)]
  have ht := card_filter_add_card_filter_not (s := univ)
    (fun z : Fin q → K => Bounded W d (n*d+1) (Oscillation.table b i z))
  rw [card_univ] at ht
  have hu : #{z : Fin q → K | Bounded W d (n*d+1) (Oscillation.table b i z)} ≤
      #{z : Fin q → K | Oscillation.Good d (Oscillation.table b i z)} :=
    card_le_card fun z hz => mem_filter.mpr ⟨mem_univ z,hh _ (mem_filter.mp hz).2⟩
  omega

theorem many [DecidableEq Z] {X : Type*} (E : Finset X) (G : Finset Z) (B : X → Finset Z)
    (hh : Fintype.card Z ≤ 2 * #G) (hg : G.Nonempty)
    (hb : ∀ x ∈ E, 2*t*#(B x) ≤ Fintype.card Z) :
    ∃ z ∈ G, t * #{x ∈ E | z ∈ B x} ≤ #E := by
  have he (z) : #{x ∈ E | z ∈ B x} = ∑ x ∈ E, if z ∈ B x then 1 else (0:ℕ) := by simp
  suffices (∑ z ∈ G, t * #{x ∈ E | z ∈ B x}) ≤ ∑ _ ∈ G, #E from
    exists_le_of_sum_le hg this
  simp only [he,← mul_sum]
  rw [sum_comm]
  have hu (x) (hx : x ∈ E) : t * (∑ z ∈ G, if z ∈ B x then 1 else (0:ℕ)) ≤ #G := by
    rw [sum_boole,Nat.cast_id]
    apply le_trans (Nat.mul_le_mul_left _
      (card_le_card (show G.filter (· ∈ B x) ⊆ B x from fun _ h => (mem_filter.mp h).2)))
    have ht := (hb x hx).trans hh
    rw [mul_assoc] at ht
    omega
  rw [mul_sum]
  exact (sum_le_sum hu).trans_eq (by simp [mul_comm])

end Coherent.Tagged.Restricted

end QGCT.Masking
