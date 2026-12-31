module

public import QGCT.Cycles.SatPrecision
public import QGCT.Cycles.SatCounter

/-!
# One bit per length can prescribe a maximal staircase

Take two fixed uniform descriptions that disagree somewhere at every length
above m. A single length selector, shared across all finite horizons, chooses
their rows so that the least machine budget strictly increases at each step.
The selected limit language lies outside P. No polynomial-time uniformity
of the selector is asserted.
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

def separated (A B : Description) (m : ℕ) : Prop :=
  ∀ n, m < n → ∃ x : List Bool, x.length = n ∧ (x ∈ A.language ↔ x ∉ B.language)

def pick (A B : Description) (b : Bool) : Description := if b then B else A

def selected (A B : Description) (v : ℕ → Bool) : Set (List Bool) :=
  {x | x ∈ (pick A B (v x.length)).language}

def short (D : Description) : Prop :=
  D.length = Polynomial.X ∧ (D.language : Set (List Bool)).Finite

def State := {D : Description // short D} × Bool

def current (q : State) : Description := q.1.val

theorem current_short (q : State) : short (current q) := q.1.property

def continuesAt (k : ℕ) (D E : Description) : Prop :=
  ∀ x w : List Bool, x.length ≤ k → w.length = x.length → D.check (x,w) = E.check (x,w)

theorem pick_length {A B : Description} (ha : A.length = Polynomial.X)
    (hb : B.length = Polynomial.X) (b : Bool) :
    (pick A B b).length = Polynomial.X := by cases b <;> simp [pick,ha,hb]

theorem continues_cutoff {k j : ℕ} {D E : Description} (h : continuesAt k D E)
    (hd : D.length = Polynomial.X) (he : E.length = Polynomial.X) (hj : j ≤ k) :
    cutoff D j = cutoff E j :=
  same_prefix_cutoff hd he fun x w hx => h x w (hx.trans hj)

variable {A B : Description} {m : ℕ}

theorem next_choice (ha : A.length = Polynomial.X) (hb : B.length = Polynomial.X)
    (hs : separated A B m) (i : ℕ) (q : State) :
    ∃ r : State, continuesAt (m+i) (current r) (current q) ∧
      (∀ x w : List Bool, x.length = m+i+1 → w.length = x.length →
        (current r).check (x,w) = (pick A B r.2).check (x,w)) ∧
      cutoff (current r) (m+i) < cutoff (current r) (m+i+1) := by
  let k := m+i
  obtain ⟨x,hx,he⟩ := hs (k+1) (by omega)
  let S := QGCT.Uniform.Search.base (cutoff (current q) k - 1)
  let b := decide (x ∈ A.language ↔ x ∈ S)
  have hv : x ∈ (pick A B b).language ↔ x ∉ S := by
    unfold pick
    split
    · next h =>
        have := of_decide_eq_true (show decide _ = true from h)
        tauto
    next h =>
      have hn : ¬(x ∈ A.language ↔ x ∈ S) := fun hh => h (decide_eq_true hh)
      tauto
  let a (y w : List Bool) :=
    if y.length ≤ k then (current q).check (y,w) else (pick A B b).check (y,w)
  obtain ⟨E,hE,hf,ht⟩ := finite_table (k+1) a
  have hc : continuesAt k E (current q) := by
    intro y w hy hw
    rw [ht _ _ (Nat.le_succ_of_le hy) hw]
    exact ite_eq_left hy
  have hn (y w : List Bool) (hy : y.length = k+1) (hw : w.length = y.length) :
      E.check (y,w) = (pick A B b).check (y,w) := by
    rw [ht _ _ hy.le hw]
    exact ite_eq_right (show ¬ y.length ≤ k by omega)
  refine ⟨((⟨E, hE,hf⟩ : {D // short D}), b), hc, hn, ?_⟩
  change cutoff E k < cutoff E (k+1)
  apply force_jump x hx
  rw [continues_cutoff hc hE (current_short q).1 le_rfl]
  apply Iff.trans _ hv
  rw [Description.accepts, Description.accepts, hE, pick_length ha hb, Polynomial.eval_X]
  exact exists_congr fun w => and_congr_right fun hw =>
    iff_of_eq (congrArg (· = true) (hn x w hx hw))

structure Section (A B : Description) (m : ℕ) (v : ℕ → Bool) (d : ℕ) (D : Description) : Prop where
  finite : short D
  table : ∀ x w : List Bool, x.length ≤ m+d → w.length = x.length →
    D.check (x,w) = (pick A B (v x.length)).check (x,w)
  jumps : ∀ i < d, cutoff D (m+i) < cutoff D (m+i+1)

def Rising (A B : Description) (m : ℕ) (v : ℕ → Bool) : Prop :=
  (∀ n ≤ m, v n = false) ∧ ∀ d, ∃ D, Section A B m v d D

theorem rising_exists (ha : A.length = Polynomial.X) (hb : B.length = Polynomial.X)
    (hs : separated A B m) : ∃ v, Rising A B m v := by
  obtain ⟨D,hd,hf,ht⟩ := finite_table m (fun x w => A.check (x,w))
  let initial : State := ((⟨D,hd,hf⟩ : {D // short D}),false)
  choose next hnext using next_choice ha hb hs
  let seq : ℕ → State := Nat.rec initial next
  have hn (i : ℕ) :
      continuesAt (m+i) (current (seq (i+1))) (current (seq i)) ∧
      (∀ x w : List Bool, x.length = m+i+1 → w.length = x.length →
        (current (seq (i+1))).check (x,w) = (pick A B (seq (i+1)).2).check (x,w)) ∧
      cutoff (current (seq (i+1))) (m+i) < cutoff (current (seq (i+1))) (m+i+1) :=
    hnext i (seq i)
  let v (n : ℕ) := (seq (n-m)).2
  have hv (n : ℕ) (hn : n ≤ m) : v n = false := by
    unfold v
    rw [Nat.sub_eq_zero_of_le hn]
    rfl
  have hu (d : ℕ) : Section A B m v d (current (seq d)) := by
    induction d with
    | zero =>
      refine ⟨current_short _,?_,by simp⟩
      intro x w hx hw
      rw [hv _ hx]
      exact ht _ _ hx hw
    | succ d ih =>
      obtain ⟨hc,he,hj⟩ := hn d
      refine ⟨current_short _,?_,?_⟩
      · intro x w hx hw
        by_cases hx' : x.length ≤ m+d
        · exact (hc x w hx' hw).trans (ih.table x w hx' hw)
        have hl : x.length = m+d+1 := by omega
        have hb : v x.length = (seq (d+1)).2 := by
          unfold v
          rw [show x.length-m = d+1 by omega]
        rw [hb]
        exact he x w hl hw
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · have hr (j : ℕ) := continues_cutoff (j := j) hc (current_short _).1 (current_short _).1
        rw [hr (j := m+i) (by omega), hr (j := m+i+1) (by omega)]
        exact ih.jumps i hi
      exact hj
  exact ⟨v,hv,fun d => ⟨_,hu d⟩⟩

variable {v : ℕ → Bool} {D : Description} {d : ℕ}

theorem Section.short_answers (hr : Section A B m v d D)
    (ha : A.length = Polynomial.X) (hb : B.length = Polynomial.X)
    (x : List Bool) (hx : x.length ≤ m+d) :
    x ∈ D.language ↔ x ∈ selected A B v := by
  change x ∈ D.language ↔ x ∈ (pick A B (v x.length)).language
  rw [Description.accepts, Description.accepts, hr.finite.1, pick_length ha hb, Polynomial.eval_X]
  exact exists_congr fun w => and_congr_right fun hw =>
    iff_of_eq (congrArg (· = true) (hr.table x w hx hw))

theorem Section.rows_eq (hr : Section A B m v d D) (hn : n ≤ m+d) :
    rows D n = rows (pick A B (v n)) n := by
  funext x w
  have hh := hr.table (List.ofFn x) (List.ofFn w) (by simpa) (by simp)
  rw [List.length_ofFn] at hh
  exact hh

theorem Section.lower (hr : Section A B m v d D) : d < cutoff D (m+d) := by
  have aux (i : ℕ) (hi : i ≤ d) : i < cutoff D (m+i) := by
    induction i with
    | zero => exact cutoff_pos _ _
    | succ i ih =>
      exact Nat.lt_of_le_of_lt (ih (by omega)) (hr.jumps _ hi)
  exact aux d le_rfl

theorem Section.rank_eq (hr : Section A B m v d D) (K : Type*) [Field K]
    {c : ℕ} (hc : cutoff D (m+d) ≤ c) :
    (grid D c (m+d) K).rank = (grid D c m K).rank + d := by
  simp only [grid_rank]
  have aux (i : ℕ) (hi : i ≤ d) :
      (seen D c (m+i)).card = (seen D c m).card + i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.add_succ m i, card_seen_step
        ((cutoff_mono D (show m+i+1 ≤ m+d by omega)).trans hc) (hr.jumps i hi)]
      rw [ih (by omega), Nat.add_assoc]
  exact aux d le_rfl

theorem Rising.outside (hr : Rising A B m v)
    (ha : A.length = Polynomial.X) (hb : B.length = Polynomial.X) :
    selected A B v ∉ P encBits := by
  intro hp
  obtain ⟨i,hi⟩ := QGCT.Uniform.Search.exhaustive hp
  obtain ⟨D,hd⟩ := hr.2 (i+1)
  apply hd.lower.not_ge
  rw [cutoff_le]
  refine ⟨⟨i,Nat.lt_succ_self _⟩,fun x hx => ?_⟩
  change x ∈ QGCT.Uniform.Search.base i ↔ x ∈ D.language
  rw [hi]
  exact (hd.short_answers ha hb x hx).symm

theorem Rising.old_grid (hr : Rising A B m v) (hd : Section A B m v d D)
    (ha : A.length = Polynomial.X) (K : Type*) [Field K] (c : ℕ) :
    grid D c m K = grid A c m K := by
  have eq (j : ℕ) (hj : j ≤ m) : cutoff D j = cutoff A j := by
    apply same_prefix_cutoff hd.finite.1 ha
    intro x w hx hw
    rw [hd.table x w (by omega) hw, hr.1 _ (hx.trans hj)]
    rfl
  ext i j
  rw [QGCT.Prefix.entry,QGCT.Prefix.entry,eq j.val (Nat.le_of_lt_succ j.isLt)]

theorem Rising.exact_rank (hr : Rising A B m v) (hd : Section A B m v d D)
    (ha : A.length = Polynomial.X) (K : Type*) [Field K]
    {c : ℕ} (hc : cutoff D (m+d) ≤ c) :
    (grid D c (m+d) K).rank = (grid A c m K).rank + d := by
  rw [hd.rank_eq K hc, hr.old_grid hd ha]

def uniformChoice (v : ℕ → Bool) :=
  ComputableInPolyTime (fun x : List Bool => v x.length) encBits encBool

theorem selectable (ha : A.length = Polynomial.X) (hb : B.length = Polynomial.X)
    (hv : uniformChoice v) :
    ∃ E : Description, E.length = Polynomial.X ∧
      (E.language : Set (List Bool)) = selected A B v ∧
      ∀ n, rows E n = rows (pick A B (v n)) n := by
  let a (p : List Bool × List Bool) :=
    if v p.1.length then B.check p else A.check p
  have ht : ComputableInPolyTime a (encProd encBits encBits) encBool :=
    (ComputableInPolyTime.comp hv (ComputableInPolyTime.fst _ _)).ite' B.efficient A.efficient
  let E : Description := ⟨Polynomial.X,a,ht⟩
  have eq (x w : List Bool) :
      E.check (x,w) = (pick A B (v x.length)).check (x,w) := by
    change a (x,w) = _
    simp only [a,pick]
    split <;> rfl
  refine ⟨E,rfl,?_,?_⟩
  · ext x
    change x ∈ E.language ↔ x ∈ (pick A B (v x.length)).language
    rw [E.accepts,Description.accepts,pick_length ha hb]
    exact exists_congr fun w => and_congr Iff.rfl (iff_of_eq (congrArg (· = true) (eq x w)))
  intro n
  funext x w
  have hh := eq (List.ofFn x) (List.ofFn w)
  rw [List.length_ofFn] at hh
  exact hh

theorem Rising.uniform_goal (hr : Rising A B m v)
    (ha : A.length = Polynomial.X) (hb : B.length = Polynomial.X)
    (hv : uniformChoice v) : YonedaAI.UniformGoal := by
  obtain ⟨E,_,he,_⟩ := selectable ha hb hv
  intro hp
  apply hr.outside ha hb
  rw [← he]
  exact hp.symm ▸ E.in_NP

end PrefixGeometry

end QGCT.Cycles
