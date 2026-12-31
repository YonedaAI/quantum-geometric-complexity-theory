module

public import QGCT.Cycles.SatRecognize

/-!
# Prescribing finite staircase minors by one accepting row per length

A uniform description of a finite language can retain an arbitrary SAT
prefix, then have a new cutoff at every length for any prescribed finite
number of steps. Only a single previously rejecting input-witness pair
per length may be changed. The site at each length can be fixed in advance.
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

theorem finite_table (m : ℕ) (a : List Bool → List Bool → Bool) :
    ∃ D : Description, D.length = Polynomial.X ∧ (D.language : Set (List Bool)).Finite ∧
      ∀ x w : List Bool, x.length ≤ m → w.length = x.length → D.check (x,w) = a x w := by
  let output (u : Input m × Input m) := (word m u.1,word m u.2)
  let R := Set.range output ∩ {p | a p.1 p.2 = true}
  have hr : R.Finite := (Set.finite_range _).subset Set.inter_subset_left
  have hp : R ∈ P (encProd encBits encBits) := hr.mem_P
  obtain ⟨f,hf,he⟩ := mem_P.mp hp
  let D : Description := ⟨Polynomial.X,f,hf⟩
  refine ⟨D,rfl,?_,?_⟩
  · apply (Set.finite_range (word m)).subset
    intro x hx
    obtain ⟨w,_,hw⟩ := (D.accepts x).mp hx
    obtain ⟨u,hu⟩ := ((he (x,w)).mpr hw).1
    exact ⟨u.1,congrArg Prod.fst hu⟩
  intro x w hx hw
  obtain ⟨i,hi⟩ := includes m x hx
  obtain ⟨j,hj⟩ := includes m w (hw ▸ hx)
  have hR : (x,w) ∈ Set.range output := ⟨(i,j),Prod.ext hi hj⟩
  apply Bool.eq_iff_iff.mpr
  exact (he (x,w)).symm.trans ⟨fun h => h.2, fun h => ⟨hR,h⟩⟩

theorem same_prefix_cutoff {D E : Description} {m : ℕ}
    (hd : D.length = Polynomial.X) (he : E.length = Polynomial.X)
    (h : ∀ x w : List Bool, x.length ≤ m → w.length = x.length → D.check (x,w) = E.check (x,w)) :
    cutoff D m = cutoff E m := by
  have hm (x : List Bool) (hx : x.length ≤ m) : x ∈ D.language ↔ x ∈ E.language := by
    rw [D.accepts, E.accepts, hd, he, Polynomial.eval_X]
    apply exists_congr
    intro w
    exact and_congr_right fun hw => iff_of_eq (congrArg (· = true) (h x w hx hw))
  have hf (c : ℕ) : Fits D c m ↔ Fits E c m := by
    apply exists_congr
    intro i
    unfold Matches
    exact forall_congr' fun x => forall_congr' fun hx => iff_congr Iff.rfl (hm x hx)
  exact le_antisymm ((cutoff_le _ _ _).mpr ((hf _).mpr (at_cutoff _ _)))
    ((cutoff_le _ _ _).mpr ((hf _).mp (at_cutoff _ _)))

/-- At the least successful budget, the last program is the only possible witness. -/
theorem unique_last {D : Description} {m : ℕ} (i : Fin (cutoff D m)) (hi : Matches D m i) :
    i.val = cutoff D m - 1 := by
  have h : cutoff D m ≤ i.val + 1 := (cutoff_le _ _ _).mpr ⟨⟨i.val, Nat.lt_succ_self _⟩,hi⟩
  omega

theorem force_jump {D : Description} {m : ℕ} (x : List Bool) (hx : x.length = m+1)
    (h : x ∈ D.language ↔ x ∉ QGCT.Uniform.Search.base (cutoff D m - 1)) :
    cutoff D m < cutoff D (m+1) := by
  by_contra! hn
  obtain ⟨i,hi⟩ := (cutoff_le D _ _).mp hn
  have he := unique_last i (QGCT.Prefix.restrict D _ hi (Nat.le_succ _))
  have hh := hi x hx.le
  rw [he,h] at hh
  exact iff_not_self hh

abbrev Sites := ∀ n, Pair n n

/-- A promise only on the prescribed finite prefix. -/
structure Nearby (m d : ℕ) (u : Sites) (D : Description) : Prop where
  length : D.length = Polynomial.X
  finite : (D.language : Set (List Bool)).Finite
  sparse : ∀ n ≤ m+d, ∀ x w, rows D n x w ≠ rows sat n x w →
    m < n ∧ (x,w) = u n ∧ rows D n x w = true ∧ rows sat n x w = false
  jumps : ∀ i < d, cutoff D (m+i) < cutoff D (m+i+1)

theorem start_nearby (m : ℕ) (u : Sites) : ∃ D, Nearby m 0 u D := by
  obtain ⟨D,hd,hf,ha⟩ := finite_table m (fun x w => sat.check (x,w))
  refine ⟨D,hd,hf,?_,by simp⟩
  intro n hn x w he
  exact (he (ha _ _ (by simpa) (by simp))).elim

theorem step_nearby {m d : ℕ} {u : Sites} {D : Description}
    (hd : Nearby m d u D) (hz : List.ofFn (u (m+d+1)).1 ∉ sat.language) :
    ∃ E, Nearby m (d+1) u E := by
  let k := m+d
  let z := List.ofFn (u (k+1)).1
  let q := List.ofFn (u (k+1)).2
  let B := QGCT.Uniform.Search.base (cutoff D k - 1)
  let a (x w : List Bool) :=
    if x.length ≤ k then D.check (x,w)
    else if x = z ∧ w = q ∧ z ∉ B then true else sat.check (x,w)
  obtain ⟨E,he,hf,ha⟩ := finite_table (k+1) a
  have hprev (x w : List Bool) (hx : x.length ≤ k) (hw : w.length = x.length) :
      E.check (x,w) = D.check (x,w) := by
    rw [ha x w (Nat.le_succ_of_le hx) hw]
    exact ite_eq_left hx
  have heq (j : ℕ) (hj : j ≤ k) : cutoff E j = cutoff D j :=
    same_prefix_cutoff he hd.length (fun x w hx => hprev x w (hx.trans hj))
  have hlz : z.length = k+1 := List.length_ofFn
  have hlq : q.length = z.length := List.length_ofFn.trans hlz.symm
  have hn : z ∉ sat.language := hz
  have hsat (w : List Bool) (hw : w.length = z.length) : sat.check (z,w) = false := by
    rw [Bool.eq_false_iff]
    exact fun h => hn ((sat.accepts z).mpr ⟨w,by rw [sat_length,Polynomial.eval_X,hw],h⟩)
  have hflip : z ∈ E.language ↔ z ∉ B := by
    rw [E.accepts, he, Polynomial.eval_X]
    constructor
    · rintro ⟨w,hw,h⟩
      rw [ha _ _ hlz.le hw] at h
      intro hzB
      simp [a, hlz, hsat w hw, hzB] at h
    intro h
    refine ⟨q,hlq,?_⟩
    rw [ha _ _ hlz.le hlq]
    simp [a,hlz,h]
  have hnew : cutoff E k < cutoff E (k+1) := by
    apply force_jump z hlz
    rw [heq _ le_rfl]
    exact hflip
  refine ⟨E,he,hf,?_,?_⟩
  · intro n hn x w hp
    by_cases hk : n ≤ k
    · have ht : rows E n x w = rows D n x w :=
        hprev _ _ (by simpa) (by simp)
      rw [ht] at hp ⊢
      exact hd.sparse n hk x w hp
    have hnk : n = k+1 := by omega
    subst n
    have ht : rows E (k+1) x w = a (List.ofFn x) (List.ofFn w) :=
      ha _ _ (by simp) (by simp)
    rw [ht] at hp ⊢
    simp only [a,List.length_ofFn, Nat.not_succ_le_self, ite_false] at hp ⊢
    split at hp
    · next hit =>
        have hx : x = (u (k+1)).1 := List.ofFn_inj.mp hit.1
        have hw : w = (u (k+1)).2 := List.ofFn_inj.mp hit.2.1
        refine ⟨by omega,Prod.ext hx hw,ite_eq_left hit,?_⟩
        rw [hx,hw]
        exact hsat q hlq
    exact (hp rfl).elim
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
  · rw [heq _ (by omega),heq _ (by omega)]
    exact hd.jumps i hi
  exact hnew

theorem sparse_extension (m d : ℕ) (u : Sites)
    (hu : ∀ n, m < n → List.ofFn (u n).1 ∉ sat.language) : ∃ D, Nearby m d u D := by
  induction d with
  | zero => exact start_nearby m u
  | succ d ih =>
    obtain ⟨D,hd⟩ := ih
    exact step_nearby hd (hu _ (by omega))

def origin : Sites := fun _ => (fun _ => false,fun _ => false)

theorem origin_reject {n : ℕ} (hn : 0 < n) : List.ofFn (origin n).1 ∉ sat.language := by
  cases n with
  | zero => omega
  | succ n =>
    rw [short_accepts sat_length]
    rintro ⟨w,hw⟩
    exact Bool.false_ne_true ((leading_false _ (show (origin (n+1)).1 0 = false from rfl)
      w).symm.trans hw)

theorem origin_extension (m d : ℕ) : ∃ D, Nearby m d origin D :=
  sparse_extension m d origin (fun _ hn => origin_reject (by omega))

theorem card_seen_step {D : Description} {l c : ℕ} (hc : cutoff D (l+1) ≤ c)
    (h : cutoff D l < cutoff D (l+1)) :
    (seen D c (l+1)).card = (seen D c l).card + 1 := by
  have he : seen D c (l+1) = insert (cutoff D (l+1)) (seen D c l) := by
    ext b
    rw [mem_insert,mem_seen,mem_seen]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,hb⟩
      rcases Nat.lt_or_eq_of_le hj with hj|rfl
      · exact .inr ⟨⟨j,Nat.le_of_lt_succ hj,rfl⟩,hb⟩
      exact .inl rfl
    rintro (rfl|⟨⟨j,hj,rfl⟩,hb⟩)
    · exact ⟨⟨_,le_rfl,rfl⟩,hc⟩
    exact ⟨⟨j,Nat.le_succ_of_le hj,rfl⟩,hb⟩
  rw [he]
  apply card_insert_of_notMem
  intro hs
  obtain ⟨j,hj,heq⟩ := ((mem_seen D c l).mp hs).1
  exact h.not_ge (heq ▸ cutoff_mono D hj)

namespace Nearby

variable {m d : ℕ} {u : Sites} {D : Description} (h : Nearby m d u D)
include h

theorem small : D.language ∈ P encBits := h.finite.mem_P

theorem previous {n : ℕ} (hn : n ≤ m) : rows D n = rows sat n := by
  funext x w
  exact by_contra fun he => (h.sparse n (by omega) x w he).1.not_ge hn

theorem old_grid (K : Type*) [Field K] (c : ℕ) : grid D c m K = grid sat c m K := by
  symm
  apply prefix_grid h.length
  intro n hn S _
  rw [h.previous hn]
  exact ⟨1, fun _ _ _ => rfl⟩

theorem order {i j : ℕ} (hij : i < j) (hj : j ≤ d) :
    cutoff D (m+i) < cutoff D (m+j) :=
  (h.jumps i (hij.trans_le hj)).trans_le (cutoff_mono D (by omega))

theorem exact_rank {c : ℕ} (hc : cutoff D (m+d) ≤ c) (K : Type*) [Field K] :
    (grid D c (m+d) K).rank = (grid sat c m K).rank + d := by
  have he (i : ℕ) (hi : i ≤ d) :
      (grid D c (m+i) K).rank = (grid sat c m K).rank + i := by
    induction i with
    | zero => simpa using congrArg Matrix.rank (h.old_grid K c)
    | succ i ih =>
      rw [grid_rank, Nat.add_succ m i, card_seen_step
        ((cutoff_mono D (show m+i+1 ≤ m+d by omega)).trans hc) (h.jumps i hi)]
      rw [← grid_rank D c (m+i) K, ih (by omega), Nat.add_assoc]
  exact he d le_rfl

theorem minor {c : ℕ} (hc : cutoff D (m+d) ≤ c) (K : Type*) [Field K] :
    ∃ (r : Fin (d+1) → Fin (c+1)) (s : Fin (d+1) → Fin (m+d+1)), ∀ i j,
      grid D c (m+d) K (r i) (s j) = if j ≤ i then 1 else 0 := by
  let r (i : Fin (d+1)) : Fin (c+1) :=
    ⟨cutoff D (m+i.val),Nat.lt_succ_of_le ((cutoff_mono D
      (show m+i.val ≤ m+d by omega)).trans hc)⟩
  let s (i : Fin (d+1)) : Fin (m+d+1) := ⟨m+i.val, by omega⟩
  refine ⟨r,s,fun i j => ?_⟩
  rw [QGCT.Prefix.entry]
  by_cases hij : j ≤ i
  · exact (ite_eq_left (cutoff_mono D (show m+j.val ≤ m+i.val by omega))).trans
      (ite_eq_left hij).symm
  exact (ite_eq_right (h.order (show i.val < j.val by omega) (by omega)).not_ge).trans
    (ite_eq_right hij).symm

theorem changes {n : ℕ} (hn : n ≤ m+d) :
    (univ.filter fun p : Pair n n => rows D n p.1 p.2 ≠ rows sat n p.1 p.2).card ≤ 1 := by
  rw [← card_singleton (u n)]
  apply Finset.card_le_card
  rintro ⟨x,w⟩ hp
  exact mem_singleton.mpr (h.sparse _ hn _ _ (mem_filter.mp hp).2).2.1

end Nearby

end PrefixGeometry

end QGCT.Cycles
