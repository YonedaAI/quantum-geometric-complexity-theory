module

public import QGCT.Cycles.SatCloudParallel

/-!
# One prefix serves the whole SAT suffix table

A family of prefixes separates accepting witness supports even when
the suffixes vary arbitrarily in length and content. A failure at
any suffix costs an entire independent row. No union bound over raw
suffixes, or over their lengths, is needed.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace CloudGeometry

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Relay
open QGCT.Deletion (Word)
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity

variable {n d p q k r : ℕ} {f : Word → Bool}


namespace Suffix
open QGCT.Deletion (formula parse clause lit semantics)
variable {I : Type} {b m t : ℕ}

structure Family (I : Type) (n m : ℕ) where
  pre : I → ℕ → Word
  lengths : ∀ i s, s ≤ m → (pre i s).length + s = n
  correct : ∀ i (x : Word), x.length ≤ m →
    (pre i x.length ++ x ∈ sat.language ↔ x ∈ sat.language)
  disjoint : ∀ i j (x y : Word) w, x.length ≤ m → y.length ≤ m →
    Relay.row n (pre i x.length ++ x) w = true →
    Relay.row n (pre j y.length ++ y) w = true → i = j

def Unified (f : Word → Bool) (n : ℕ) (c : Bool) :=
  ∀ x : Word, x.length = n → x ∉ sat.language → f x = c

def Exact (f : Word → Bool) (m : ℕ) (P : ℕ → Word) (c : Bool) :=
  ∀ x : Word, x.length ≤ m → (x ∈ sat.language ↔ f (P x.length ++ x) ≠ c)

def Contains (f : Word → Bool) (n m : ℕ) :=
  ∃ c : Bool, Unified f n c ∧
    ∃ P : ℕ → Word, (∀ s ≤ m, (P s).length+s = n) ∧ Exact f m P c

def Family.apply (F : Family I n m) (i : I) (x : Word) := F.pre i x.length ++ x

theorem Family.length (F : Family I n m) (i : I) (x : Word) (hx : x.length ≤ m) :
    (F.apply i x).length = n := by
  rw [Family.apply,List.length_append,F.lengths _ _ hx]

theorem Family.fixed (F : Family I n m) {x : Word} (hx : x.length ≤ m)
    (hp : x ∈ sat.language) : Separated (fun i => F.apply i x) n :=
  ⟨fun i => F.length i x hx,fun i => (F.correct i x hx).mpr hp,
    fun _ _ _ hi hj => F.disjoint _ _ _ _ _ hx hx hi hj⟩

def Family.bad [Fintype I] (F : Family I n m) (f : Word → Bool) (c : Bool) :=
  univ.filter fun i => ¬ Exact f m (F.pre i) c

theorem Family.bad_cloud [Fintype I] (F : Family I n m)
    {c : Bool} (hc : Unified f n c) (hd : NegativeColor f n c) :
    Nonempty (Cloud f n (F.bad f c).card) := by
  let S := F.bad f c
  have hh (i : S) : ∃ x : Word, x.length ≤ m ∧ x ∈ sat.language ∧ f (F.apply i x) = c := by
    by_contra! he
    apply (mem_filter.mp i.property).2
    intro x hx
    refine ⟨he x hx,fun hn => ?_⟩
    by_contra hw
    exact hn (hc _ (F.length i x hx) (mt (F.correct i x hx).mp hw))
  choose x hx hp he using hh
  let Y := fun i : S => F.apply i (x i)
  have hs : Separated Y n := by
    refine ⟨fun i => F.length _ _ (hx i),fun i =>
      (F.correct _ _ (hx i)).mpr (hp i),fun i j w hi hj => ?_⟩
    exact Subtype.ext (F.disjoint _ _ _ _ _ (hx i) (hx j) hi hj)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  exact hs.cloud hd e.toEmbedding fun _ => he _


theorem Family.alternative [Fintype I] (F : Family I n m) (f : Word → Bool)
    (hm : 2 ≤ m) {M : ℕ} (hM : 2*M < Fintype.card I) :
    (∃ z > M, Nonempty (Cloud f n z)) ∨
    ∃ c : Bool, Unified f n c ∧ (F.bad f c).card ≤ M := by
  by_cases hs : ∃ z > M, Nonempty (Cloud f n z)
  · exact Or.inl hs
  right
  obtain ⟨x,hx,hp⟩ := QGCT.Relay.positive hm
  let Y := fun i => F.apply i x
  have ht : Separated Y n := F.fixed hx.le hp
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp ((Nat.zero_le _).trans_lt hM)
  have hz : [false].length ≤ m := by simp;omega
  let y := F.apply i [false]
  let c := f y
  have hd : NegativeColor f n c :=
    ⟨y,F.length i _ hz,mt (F.correct i _ hz).mp (starts_dark []),rfl⟩
  have hb (b : Bool) (h : NegativeColor f n b) : (classSet f Y b).card ≤ M :=
    le_of_not_gt fun he => hs ⟨_,he,ht.class_cloud h⟩
  have hc : Unified f n c := by
    intro w hw hw'
    by_contra he
    have hu := hb c hd
    have hv := hb (!c) ⟨w,hw,hw',Bool.eq_not_of_ne he⟩
    have := class_total f Y c
    omega
  exact ⟨c,hc,le_of_not_gt (fun he => hs ⟨_,he,F.bad_cloud hc hd⟩)⟩

theorem Family.contains [Fintype I] (F : Family I n m)
    {c : Bool} (hc : Unified f n c) (hs : (F.bad f c).card < Fintype.card I) :
    Contains f n m := by
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show (F.bad f c).card < (univ : Finset I).card from by simpa using hs)
  exact ⟨c,hc,F.pre i,F.lengths i,Classical.byContradiction
    (fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))⟩

theorem Family.obstruction [Fintype I] (F : Family I n m) (hm : 2 ≤ m)
    {M : ℕ} (hM : 2*M < Fintype.card I) (h : ¬ Contains f n m) :
    ∃ z > M, Nonempty (Cloud f n z) := by
  rcases F.alternative f hm hM with hh|⟨c,hc,hs⟩
  · exact hh
  exact False.elim (h (F.contains hc (by omega)))

theorem Family.rigidity [Fintype I] (F : Family I n m) (ha : Assisted f d)
    (hm : 2 ≤ m) (hs : 2*(36*(n+1)^(d*2)) < Fintype.card I) :
    ∃ c : Bool, Unified f n c ∧ (F.bad f c).card ≤ 36*(n+1)^(d*2) := by
  rcases F.alternative f hm hs with ⟨_,hz,⟨C⟩⟩|hh
  · exact False.elim (hz.not_ge (C.bound ha))
  exact hh

end Suffix

end CloudGeometry

end QGCT.Cycles
