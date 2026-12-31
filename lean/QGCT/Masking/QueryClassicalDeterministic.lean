module

public import QGCT.Masking.QueryClassicalPure

/-!
# Classical meaning of the unit one-norm constraints

Conversely, a unit initial one-norm and gate-column one-norm force
a single deterministic adaptive path. Arbitrary final binary effects
only randomize the decision at a leaf. Thus at each finite depth
the strongest probability gap equals the best transcript variation.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments QGCT.Quantum
open Cslib.Quantum (ket norm_ket)
open scoped Classical

namespace Coherent.ClassicalPath

open Cycles (Policy GateCap Adaptive Outcomes)

variable {n t c : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
    {f g : BooleanFunction n} {ε : ℝ}

def location (s : Wire n Z) (M : ℕ → Wire n Z → Wire n Z)
    (y : BitString t) : ℕ → Wire n Z
  | 0 => s
  | r+1 => M r (update (location s M y r) (if h : r < t then y ⟨r,h⟩ else false))

variable {s : Wire n Z} {M : ℕ → Wire n Z → Wire n Z} {y : BitString t}

omit [Fintype Z] [DecidableEq Z] in
theorem prefix_eq (s : Wire n Z) (M : ℕ → Wire n Z → Wire n Z)
    {y z : BitString t} (r : ℕ) (h : ∀ j : Fin t, j.val < r → y j = z j) :
    location s M y r = location s M z r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [location,location,ih (fun j hj => h j (by omega))]
    split_ifs with hr
    · rw [h ⟨r,hr⟩ (by simp)]
    rfl

def policy (s : Wire n Z) (M : ℕ → Wire n Z → Wire n Z) (t : ℕ) : Policy n t where
  addr y i := (location s M y i.val).1.1
  past i y z h := by rw [prefix_eq s M i.val h]

theorem follows_steps {x : Space n Z} {U : Gates n Z}
    (hx : Single x s) (hm : ∀ j < t, ∀ i, Single (U j (ket i)) (M j i))
    (h : (policy s M t).consistent f y) (r : ℕ) (hr : r ≤ t) :
    Single (queryRun x U (bitOracle _ f) r) (location s M y r) := by
  induction r with
  | zero => exact hx
  | succ r ih =>
    have hh := (ih (by omega)).read f
    have he : f (location s M y r).1.1 = y ⟨r,hr⟩ := h ⟨r,hr⟩
    rw [he] at hh
    rw [queryRun,location,dite_eq_left (show r < t from hr)]
    exact hh.gate _ (hm r hr _)

theorem extract {E : Experiment n t} (he : GateCap E 1 1) :
    ∃ (P : Policy n t) (w : BitString t → ℝ), (∀ y, 0 ≤ w y ∧ w y ≤ 1) ∧
      Follows E P w := by
  obtain ⟨s,hs⟩ := single E.unit he.1
  obtain ⟨M,hm⟩ := route E.U he.2
  refine ⟨policy s M t,fun y => prob E.A (ket (location s M y t)),?_,?_⟩
  · intro y
    simpa only [norm_ket,one_pow] using E.effect (ket (location s M y t))
  intro u y hy
  exact (follows_steps hs hm hy t le_rfl).prob_eq E.A

theorem equivalent :
    Outcomes (fun E : Experiment n t => GateCap E 1 1) f g c ε ↔
      Adaptive f g c t ε := by
  refine ⟨adaptive le_rfl le_rfl,?_⟩
  intro h E he
  obtain ⟨P,w,hw,hp⟩ := extract he
  exact (hp.bound hw f g c).trans (h t le_rfl P)

open Mixed

theorem schedule (U : Schedule) (b : ℝ) :
    coherent U (physical 1 1) b = Mixed.adaptive U b := by
  funext n x y
  exact propext ⟨fun h t c hc => equivalent.mp (h t c hc),
    fun h t c hc => equivalent.mpr (h t c hc)⟩

theorem threshold {U : Schedule} {b : ℝ} (hb : 0 < b) (hu : PrefixSmall U b)
    (he : ∀ n d, ∀ c ∈ U n d, 0 < c → Even c → b^2 ≠ 2^(c+1)) :
    let M := coherent U (physical 1 1) b
    let ok := Magnitude.Enough (admitted (down U) b)
    (Magnitude.Preserves M size ↔ ok) ∧ (Magnitude.Preserves M batchSize ↔ ok) := by
  rw [schedule]
  exact (adaptive_probes U b).classify hb hu he

end Coherent.ClassicalPath

end QGCT.Masking
