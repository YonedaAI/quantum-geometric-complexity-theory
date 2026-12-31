module

public import QGCT.Masking.QueryProfileHierarchy

/-!
# A uniform profile for mixed arithmetic and physical measurements

Apply `Profile.hierarchy` to this result at any budget. The order set
is independent of the budget used to measure computation.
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

theorem Profile.vacuous : Profile α (fun _ => ∅) (fun _ _ _ => True) := by
  refine ⟨?_,Fusion.vacuous.lower⟩
  intro _
  exact ⟨fun _ => 0,by fun_prop,Eventually.of_forall fun _ _ h => (h.elim)⟩

variable {I : Type*} {O : I → ℕ → Set ℕ} {F : I → Magnitude.Tests}

theorem Profile.on_set (h : ∀ i, Profile α (O i) (F i)) (s : Set I) (hs : s.Finite) :
    Profile α (pooled O s) (allTests F s) := by
  induction s,hs using Set.Finite.induction_on with
  | empty =>
    have hO : pooled O ∅ = fun _ => ∅ := by ext; simp [pooled]
    have hF : allTests F ∅ = fun _ _ _ => True := by funext; simp [allTests]
    rw [hO,hF]
    exact Profile.vacuous
  | @insert i s _ _ ih =>
    have hO : pooled O (insert i s) = Joint.union (O i) (pooled O s) := by
      ext n d
      simp [pooled,Joint.union,or_and_right,exists_or]
    have hF : allTests F (insert i s) = pair (F i) (allTests F s) := by
      funext n f g
      simp [allTests,pair]
    rw [hO,hF]
    exact (h i).union ih

theorem Profile.family [Finite I] (h : ∀ i, Profile α (O i) (F i)) :
    Profile α (fun n => {d | ∃ i, d ∈ O i n}) (fun n f g => ∀ i, F i n f g) := by
  have hO : pooled O Set.univ = fun n => {d | ∃ i, d ∈ O i n} := by ext; simp [pooled]
  have hF : allTests F Set.univ = fun n f g => ∀ i, F i n f g := by funext; simp [allTests]
  rw [← hO,← hF]
  exact Profile.on_set h _ Set.finite_univ

open QGCT.Langlands QGCT.Langlands.Arithmetic FiniteField

variable {K : Type*} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} [NeZero m] {H : Subgroup (Gal(Extension K p m / K))}
    [Fintype (Gal(Extension K p m / K) ⧸ H)] [DecidableEq (Gal(Extension K p m / K) ⧸ H)]
    (h : 2 ∣ Nat.card H) (s t : CosetSection H) (W : ℕ → ℕ → Set (Place K))
    {R P X Y : Schedule} {L B u v w e : ℝ} {Q : ℕ → ℕ}

theorem Profile.arithmetic (ha : 0 < α) (hl : α ≤ 1) (hb : 2 ≤ b)
    (hw : Mixed.high_capped (Mixed.cycles H W) (adjust α b)) :
    Profile α (Mixed.visible H W (adjust α b)) (Mixed.places h s t W b) := by
  rw [Mixed.places_eq h s t W (by linarith : 0 < b),Mixed.visible_eq]
  exact Profile.entries ha hl hb hw

theorem Profile.combined (hal : 0 < α) (hal' : α ≤ 1)
    (hu : 2 ≤ u) (hw : Mixed.high_capped (Mixed.cycles H W) (adjust α u))
    (hv : 2 ≤ v) (hR : Mixed.PrefixSmall R (adjust α v)) (ht : Mixed.Probes R v T)
    (hw' : 2 ≤ w) (hP : Mixed.PrefixSmall P (adjust α w)) (hl : 2 ≤ L) (he : 1 ≤ B)
    (hq : Sparsify.Geometric Q a) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (hX : Mixed.PrefixSmall X (adjust α (Real.sqrt a*b)))
    (he' : 2 ≤ e) (hY : ∀ n t, ∀ c ∈ Y n t, c ≤ j) :
    let data := pair (Mixed.places h s t W u) (pair T (pair (Mixed.coherent P (Mixed.physical L B) w)
      (pair (Joint.sparse X Q b) (Joint.full Y e))))
    let usable := Joint.union (Mixed.visible H W (adjust α u)) (Joint.union (Mixed.admitted (Mixed.down R) (adjust α v))
      (Joint.union (Mixed.admitted (Mixed.doubled P) (adjust α w))
        (Joint.union (Mixed.admitted (Mixed.doubled X) (adjust α (Real.sqrt a*b))) (Joint.active Y))))
    Profile α usable data :=
  (Profile.arithmetic h s t W hal hal' hu hw).union
    ((Profile.transcripts hal hal' hv hR ht).union
      ((Profile.physical hal hal' hw' hP hl he).union
        ((Profile.supported hal hal' hq ha hb hX).union
          (Profile.unrestricted α he' hY))))

end Coherent.Quotients.Fusion

end QGCT.Masking
