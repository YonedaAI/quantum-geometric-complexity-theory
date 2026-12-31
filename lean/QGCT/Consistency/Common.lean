module

public import QGCT.Consistency.QueryGain

/-!
# A common label surviving arbitrary edits

Below the unrestricted shared gate bound every untouched tag
contains an opposed pair with identical labels. Counting those
pairs gives one label witnessing many independent violations.
The choice of the pair precedes any Boolean decision applied
to that label.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.LocalBits

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}


variable {G : Word → BitString k} {E : Finset Word} {tag : BitString r}

theorem opposed (tag : BitString r) (hc : Signals.cost G n < charge (n-extent r) k) :
    ∃ x y, Signals.Opposed G tag n x y := by
  by_contra hn
  apply hc.not_ge
  apply fixed_tag (tag := tag)
  intro x y hx hy hl hm he
  exact ⟨fun h => of_not_not fun hh => hn ⟨x,y,hx,hy,hl,hm,h,hh,he⟩,
    fun h => of_not_not fun hh => hn ⟨y,x,hy,hx,hm,hl,h,hh,he.symm⟩⟩

structure Common (G : Word → BitString k) (n r : ℕ) (E : Finset Word) where
  tags : Finset (BitString r)
  label : BitString k
  yes : BitString r → Word
  no : BitString r → Word
  count : 2^r ≤ E.card + 2^k*tags.card
  clean : ∀ u ∈ tags, untouched E u
  pair : ∀ u ∈ tags, Signals.Opposed G u n (yes u) (no u)
  same : ∀ u ∈ tags, G (yes u) = label

theorem common (E : Finset Word) (hc : Signals.cost G n < charge (n-extent r) k) :
    Nonempty (Common G n r E) := by
  choose yes no h using fun tag : BitString r => opposed tag hc
  let U := Fragment.free E r
  let V (a : BitString k) := U.filter fun u => G (yes u) = a
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => (V a).card) univ_nonempty
  refine ⟨V a,a,yes,no,?_,fun u hu => (mem_filter.mp (mem_filter.mp hu).1).2,
    fun u _ => h u,fun u hu => (mem_filter.mp hu).2⟩
  have hi : U.card = ∑ b, (V b).card := card_eq_sum_card_fiberwise
    (f := fun u => G (yes u)) (fun _ _ => mem_univ _)
  have ht := hi.trans_le (sum_le_sum ha)
  rw [sum_const,smul_eq_mul,card_univ,BitString.card] at ht
  rw [Nat.add_comm]
  exact (count E r).trans (Nat.add_le_add_right ht _)

theorem Common.failure (C : Common G n r E) (H : BitString k → Bool)
    (h : ∀ x : Word, x.length = n → x ∉ E → f x = H (G x)) :
    ∀ tag ∈ C.tags, ∃ x y z : Word, Clash (Master.language f) tag n x y z ∧
      f x = H C.label ∧ (x.Sublist (C.yes tag) ∨ x.Sublist (C.no tag)) ∧
      x ∉ E ∧ y ∉ E ∧ z ∉ E ∧ conflict x y z (f x) (f y) (f z) = true := by
  intro u hu
  have hp := C.pair u hu
  have hc := C.clean u hu
  have he : f (C.yes u) = H C.label := (h _ hp.size (hc _ hp.left)).trans
    (congrArg H (C.same u hu))
  have hn : f (C.yes u) = f (C.no u) := by
    rw [h _ hp.size (hc _ hp.left),h _ hp.size' (hc _ hp.right),hp.equal]
  obtain ⟨x,y,z,hh,hx,hs,ht⟩ := hp.failure hn
  exact ⟨x,y,z,hh,hx.trans he,hs,hc _ hh.first,hc _ hh.second,hc _ hh.third,ht⟩

theorem Common.disjoint (C : Common G n r E) {u v : BitString r} (hu : u ∈ C.tags)
    (hv : v ∈ C.tags) {w : BitString n}
    (h₁ : Relay.row n (C.yes u) w = true) (h₂ : Relay.row n (C.yes v) w = true) : u = v := by
  obtain ⟨x,hx⟩ := (C.pair u hu).left
  obtain ⟨y,hy⟩ := (C.pair v hv).left
  rw [hx] at h₁
  rw [hy] at h₂
  exact Locks.orthogonal h₁ h₂

end QGCT.Consistency.LocalBits
