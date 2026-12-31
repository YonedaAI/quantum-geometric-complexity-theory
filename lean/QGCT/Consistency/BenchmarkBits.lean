module

public import QGCT.Consistency.BitTrees
public import QGCT.Consistency.Dichotomy

/-!
# The same gate bound on a restricted set of tests

The moving-bit argument only inspects the prescribed clean
words and their single-bit changes. Agreement with their
certified values suffices. Every other answer is free.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Benchmark

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Finset
open _root_.Turing _root_.Turing.MultiTapeTM
open QGCT.Prefix
open QGCT.Deletion
open QGCT.Consistency.Locks
open QGCT.Consistency.Locks.Window

variable {n m p q d r i j k : ℕ} {a b c e : Bool} {x y z : Word}

open QGCT.Consistency.Pruning QGCT.Consistency.Fragment Cslib.Circuits Cslib.Circuits.Boolean

variable {f : Word → Bool} {B : Finset (Fin n)} {u w : BitString n} {l h : Fin n}

open QGCT.Consistency.LocalBits

variable {F : Set Word} {tag : BitString r}


def Tracks (f : Word → Bool) (tag : BitString r) (n : ℕ) :=
  ∀ (x : Word) (a : Bool), (Locks.code tag).length+x.length = n →
    Clean x a → f (Locks.code tag ++ x) = a

theorem fire (ht : Tracks f tag n) (hu : List.ofFn u = Locks.code tag ++ x)
    (hv : setBits B w u = u) (hl : l ∉ B) (hp : (Locks.code tag).length ≤ l.val)
    (hx : Move x (l.val-(Locks.code tag).length) a) :
    Pruning.Active (slice f n ∘ setBits B w) l u := by
  refine ⟨Function.update u l (!(u l)),⟨by simp,fun i hi => (Function.update_of_ne hi _ _).symm⟩,?_⟩
  have hn := congrArg List.length hu
  rw [List.length_ofFn,List.length_append] at hn
  have hy := ht _ _ (by rw [turn,List.length_set]; omega : (Locks.code tag).length +
    (turn x (l.val-(Locks.code tag).length)).length = n) hx.2.2
  simp only [Function.comp_apply,hv,assign_update hv hl,slice,updated,hu,
    List.set_append_right _ _ hp]
  rw [ht _ _ hn.symm hx.2.1]
  rw [turn,bit_value hu hp] at hy
  rw [hy]
  cases a <;> decide

theorem survive_pair (ht : Tracks f tag n) (hb : B ⊆ LocalBits.segment n (Locks.code tag).length)
    (hs : Spread 11 B) (w : BitString n) (hl : l ∈ LocalBits.segment n (Locks.code tag).length \ B)
    (hh : h ∈ LocalBits.segment n (Locks.code tag).length \ B) (hlh : l < h) :
    Cross (slice f n ∘ setBits B w) l h := by
  intro b
  obtain ⟨hp,hq⟩ := LocalBits.room hb hs w
  obtain ⟨hl,hl'⟩ := mem_sdiff.mp hl
  obtain ⟨hh,hh'⟩ := mem_sdiff.mp hh
  have h₁ := (mem_filter.mp hl).2.1
  have h₂ := (mem_filter.mp hh).2.2
  let d := h.val-l.val
  have hd : d ≠ 0 := by unfold d; omega
  have hg : l.val+d = h.val := by unfold d; omega
  have hn (j : Fin n) (hj : j ∉ B) : j.val ∉ (LocalBits.marks hs w).sites := by
    intro hy
    obtain ⟨i,hi,he⟩ := mem_image.mp hy
    exact hj ((Fin.ext he) ▸ hi)
  obtain ⟨x,hx,hc,hx'⟩ := LocalBits.spans (i := l.val) (d := d) hp hq (hn _ hl')
    (by rw [hg]; exact hn _ hh') h₁ (by omega) b
  obtain ⟨u,hu⟩ := encode (show (Locks.code tag ++ x).length = n by rw [List.length_append,hx])
  rw [Fire,ite_eq_right hd,show l.val-(Locks.code tag).length+d = h.val-(Locks.code tag).length by omega] at hx'
  obtain ⟨a,ha,hb',he⟩ := hx'
  have hv := LocalBits.marks_fit hb hs hu hc
  refine ⟨u,fire ht hu hv hl' (by omega) ha,fire ht hu hv hh' (by omega) hb',?_⟩
  rwa [bit_value hu (l := l) (by omega),bit_value hu (l := h) (by omega)] at he

theorem survives (ht : Tracks f tag n) : Survives (slice f n) (LocalBits.segment n (Locks.code tag).length) 11 := by
  intro B hb hs w i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact survive_pair ht hb hs w hi hj h
  exact (survive_pair ht hb hs w hj hi h).swap



theorem active (ht : Tracks f tag n) (hu : List.ofFn u = Locks.code tag ++ x)
    (hp : (Locks.code tag).length ≤ l.val) (hx : Move x (l.val-(Locks.code tag).length) a) :
    Pruning.Active (slice f n) l u := by
  have hz : setBits ∅ u = id := by ext; simp [setBits]
  have hh := fire ht hu (w := u) (B := ∅) (by rw [hz]; rfl) (notMem_empty _) hp hx
  rwa [hz,Function.comp_id] at hh

theorem free (ht : Tracks f tag n)
    (hl : l ∈ LocalBits.segment n (Locks.code tag).length)
    (hh : h ∈ LocalBits.segment n (Locks.code tag).length) (hlh : l < h) :
    Free (slice f n) l h := by
  intro a b
  have h₁ := (mem_filter.mp hl).2.1
  have h₂ := (mem_filter.mp hh).2.2
  let d := h.val-l.val
  have hd : d ≠ 0 := by unfold d; omega
  obtain ⟨x,hx,hg,he⟩ := LocalBits.all_bits (q := n) hd h₁ (by unfold d; omega) a b
  obtain ⟨u,hu⟩ := encode (show (Locks.code tag ++ x).length = n by
    rw [List.length_append,hx])
  rw [Fire,ite_eq_right hd,show l.val-(Locks.code tag).length+d =
    h.val-(Locks.code tag).length by unfold d; omega] at hg
  obtain ⟨_,hl,hh,hf⟩ := hg
  rw [bit_value hu (l := l) (by omega)] at he
  rw [bit_value hu (l := l) (by omega),bit_value hu (l := h) (by omega),he] at hf
  exact ⟨u,active ht hu (by omega) hl,active ht hu (by omega) hh,he,
    (show ∀ a x b : Bool, (a ^^ x) = (a ^^ b) → x = b by decide) _ _ _ hf⟩

theorem rich (ht : Tracks f tag n) :
    Rich (slice f n) (LocalBits.segment n (Locks.code tag).length) := by
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact free ht hi hj h
  exact (free ht hj hi h).swap


theorem gates (h : Tracks f tag n) :
    LocalBits.charge (n-extent r) 1 ≤ Centered.excess (Master.language f) n := by
  rw [Centered.excess_eq,slice_eq]
  by_cases hh : 2 ≤ (LocalBits.segment n (Locks.code tag).length).card
  · have he := Observer.improved (rich h) (survives h) hh
    rw [LocalBits.length,Locks.code_size] at he
    change 75*(n-extent r-35) ≤ 37*complexity interpretation (Circuits.single (slice f n)) + 75 at he
    unfold LocalBits.charge
    omega
  rw [LocalBits.length,Locks.code_size] at hh
  unfold LocalBits.charge
  omega

end QGCT.Consistency.Benchmark
