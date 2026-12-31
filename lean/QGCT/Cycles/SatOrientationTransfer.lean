module

public import QGCT.Cycles.SatOrientationNegative

/-!
# Independently prescribed answers on a dense set and on canonical SAT negatives

Both prescriptions are ordinary polynomial languages. The same fixed
comparison realizes every prescribed row at every subsequent length.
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

namespace Orientation

open Cslib.Logic.PL
variable {A B D : Description} {R : List Bool → Bool}

open QGCT.Catalog.Split (Singletons)
variable {f g : List Bool → Bool}

def target (b : ℕ) (f g : List Bool → Bool) (x : List Bool) :=
  if originalNo x then f (readStamp b x) else g x

theorem target_time (b : ℕ) (hf : Legal f) (hg : Legal g) : Legal (target b f g) :=
  originalNo_time.ite' (hf.comp (readStamp_time b)) hg

def protect (b : ℕ) (f g : List Bool → Bool) (x : List Bool) :=
  negative x && !target b f g x

theorem protect_time (b : ℕ) (hf : Legal f) (hg : Legal g) : Legal (protect b f g) :=
  ComputableInPolyTime.bool_and.comp (negative_time.prod
    (ComputableInPolyTime.bool_not.comp (target_time b hf hg)))

def substitute (b : ℕ) (hf : Legal f) (hg : Legal g) :=
  preserve (protect_time b hf hg) (max 100 b)

theorem substitute_fixed (b : ℕ) (hf : Legal f) (hg : Legal g) :
    Bounded (substitute b hf hg) ∧ Keeps (fun _ => false) b (substitute b hf hg) := by
  have h := preserved (protect_time b hf hg) b
  refine ⟨(bounded_iff _).mpr ((preserve_poly ..).mpr ?_),
    ⟨h.length,fun _ hx => (Bool.false_ne_true hx).elim,
      h.single,h.first,h.pairs,h.orbit⟩⟩
  refine ⟨∅,empty_mem_P,fun x hx => ?_⟩
  have he := negative_no (Bool.and_eq_true_iff.mp hx).1
  simp [he]

theorem substitute_check (b : ℕ) (hf : Legal f) (hg : Legal g) {x : List Bool}
    (hx : negative x = true) (hs : ¬ Singletons (cnfDecoder.decode x))
    (hl : max 100 b < x.length) (w : List Bool) (hw : w.length = x.length) :
    (substitute b hf hg).check (x,w) = target b f g x := by
  have hz (v : List Bool) (hv : v.length = x.length) : sat.check (x,v) = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    exact negative_no hx ((sat.accepts _).mpr
      ⟨v,by rw [sat_length,Polynomial.eval_X,hv],he⟩)
  have hc : cover (protect b f g) (max 100 b) x = !target b f g x := by
    rw [Bool.eq_iff_iff,cover_iff,protect,hx]
    simp [hl.not_ge,hs]
  rw [substitute,preserve,adjust_check,change,hc,hz _ hw,hz _ List.length_replicate]
  simp

theorem canonical_check (b : ℕ) (hf : Legal f) (hg : Legal g) (y w : List Bool)
    (hw : w.length = (stamp b y).length) :
    (substitute b hf hg).check (stamp b y,w) = f y := by
  have hz : originalNo (stamp b y) = true := originalNo_blank _
  rw [substitute_check b hf hg (by simp [negative,hz]) (stamp_not_single b y)
    (by rw [stamp_length];omega) _ hw,target,ite_eq_left hz,read_stamp]

theorem canonical_answer (b : ℕ) (hf : Legal f) (hg : Legal g) (y : List Bool) :
    stamp b y ∈ (substitute b hf hg).language ↔ f y = true := by
  rw [Description.accepts,(substitute_fixed b hf hg).2.length,Polynomial.eval_X]
  constructor
  · rintro ⟨w,hw,he⟩
    exact (canonical_check _ _ _ _ _ hw).symm.trans he
  intro he
  exact ⟨_,List.length_replicate,(canonical_check b hf hg y
    (List.replicate _ false) List.length_replicate).trans he⟩

theorem raw_answer (b : ℕ) (hf : Legal f) (hg : Legal g) (u v : List Bool)
    (hl : max 100 b < (u ++ marker ++ v).length) :
    u ++ marker ++ v ∈ (substitute b hf hg).language ↔ g (u ++ marker ++ v) = true := by
  rw [substitute,preserve,adjusted_mem sat_length,cover_iff,protect,negative,
    emptyClause_marked,originalNo_marked,target,originalNo_marked]
  simp only [not_single,hl.not_ge,marked_no]
  simp

def mistakes (D : Description) (L : Set (List Bool)) (n : ℕ) :=
  univ.filter fun x : BitString n => ¬(List.ofFn x ∈ D.language ↔ List.ofFn x ∈ L)

theorem mistakes_bound (b : ℕ) (hf : Legal f) (hg : Legal g) {L : Set (List Bool)}
    (he : ∀ x, x ∈ L ↔ g x = true) (hn : max 100 b < n) :
    (mistakes (substitute b hf hg) L n).card ≤ (2^16-1)^(n/16) * 2^(n%16) := by
  have h : mistakes (substitute b hf hg) L n ⊆ clear n := by
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro ⟨u,v,hv⟩
    apply (mem_filter.mp hx).2
    have hl : max 100 b < (u ++ marker ++ v).length := by rw [← hv,List.length_ofFn]; exact hn
    rw [hv,raw_answer b hf hg u v hl,he]
  apply (card_le_card h).trans
  have hc := clear_bound (n/16) (n%16)
  rw [show 16*(n/16)+n%16=n by omega] at hc
  exact hc

end Orientation

end PrefixGeometry

end QGCT.Cycles
