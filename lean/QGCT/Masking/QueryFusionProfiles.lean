module

public import QGCT.Masking.QueryFusionSupport

/-!
# Joint arithmetic and physical profiles on structured references

Each channel has its own precision, orders, and admissible powers.
The reference may use a different quotient at each leaf. No structural
hypothesis is imposed on the challenger.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union pooled allTests sparse full active)

variable {α a b : ℝ} {j : ℕ} {T : Magnitude.Tests}

theorem vacuous : Criterion α (fun _ => ∅) (fun _ _ _ => True) := by
  refine ⟨?_,2,by norm_num,fun _ => 0,by fun_prop,Eventually.of_forall fun _ _ _ _ _ _ => trivial⟩
  intro r K hK f g h
  exact Joint.vacuous.upper K hK f g (h.mono fun _ hh => hh.imp_right And.right)

variable {I : Type*} {O : I → ℕ → Set ℕ} {F : I → Magnitude.Tests}

theorem Criterion.on_set (h : ∀ i, Criterion α (O i) (F i)) (s : Set I) (hs : s.Finite) :
    Criterion α (pooled O s) (allTests F s) := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    have hO : pooled O ∅ = fun _ => ∅ := by ext; simp [pooled]
    have hF : allTests F ∅ = fun _ _ _ => True := by funext; simp [allTests]
    rw [hO,hF]
    exact vacuous
  | @insert i s _ _ ih =>
    have hO : pooled O (insert i s) = union (O i) (pooled O s) := by
      ext n d
      simp [pooled,union,or_and_right,exists_or]
    have hF : allTests F (insert i s) = pair (F i) (allTests F s) := by
      funext n f g
      simp [allTests,pair]
    rw [hO,hF]
    exact (h i).combine ih

theorem Criterion.family [Finite I] (h : ∀ i, Criterion α (O i) (F i)) :
    Criterion α (fun n => {d | ∃ i, d ∈ O i n}) (fun n f g => ∀ i, F i n f g) := by
  have hO : pooled O Set.univ = fun n => {d | ∃ i, d ∈ O i n} := by ext; simp [pooled]
  have hF : allTests F Set.univ = fun n f g => ∀ i, F i n f g := by funext; simp [allTests]
  rw [← hO,← hF]
  exact Criterion.on_set h _ Set.finite_univ

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (W : ℕ → ℕ → Set (Place K))
    {R P X Y : Schedule} {L B u v w e : ℝ} {Q : ℕ → ℕ}

theorem combined (hal : 0 < α) (hal' : α ≤ 1) (r : ℕ)
    (hu : 2 ≤ u) (hw : Mixed.high_capped (Mixed.cycles H W) (adjust α u))
    (hv : 2 ≤ v) (hR : Mixed.PrefixSmall R (adjust α v)) (ht : Mixed.Probes R v T)
    (hw' : 2 ≤ w) (hP : Mixed.PrefixSmall P (adjust α w)) (hl : 2 ≤ L) (he : 1 ≤ B)
    (hq : Sparsify.Geometric Q a) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hX : Mixed.PrefixSmall X (adjust α (Real.sqrt a*b)))
    (he' : 2 ≤ e) (hY : ∀ n t, ∀ c ∈ Y n t, c ≤ j) :
    let data := pair (Mixed.places h s t W u) (pair T (pair (Mixed.coherent P (Mixed.physical L B) w)
      (pair (sparse X Q b) (full Y e))))
    let usable := union (Mixed.visible H W (adjust α u)) (union (Mixed.admitted (Mixed.down R) (adjust α v))
      (union (Mixed.admitted (Mixed.doubled P) (adjust α w))
        (union (Mixed.admitted (Mixed.doubled X) (adjust α (Real.sqrt a*b))) (active Y))))
    (Preserves size (width α) id r data ↔ Enough usable) ∧
      (Preserves batchSize (width α) id r data ↔ Enough usable) :=
  ((arithmetic h s t W hal hal' hu hw).combine ((transcripts hal hal' hv hR ht).combine
    ((physical hal hal' hw' hP hl he).combine ((supported hal hal' hq ha hb hX).combine
      (unrestricted α he' hY))))).sharp hal hal' r

end Coherent.Quotients.Fusion

end QGCT.Masking
