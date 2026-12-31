module

public import QGCT.Cycles.SatOrientationExtension

/-!
# A fixed forcing word and the density of erroneous answers

The results concern the actual total binary language. They do not put
any distribution on canonical formulas.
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

def mixed : List Bool := [false,true,false,true,true,false]

def marker : List Bool := false :: false :: false :: delimit mixed

theorem marker_length : marker.length = 16 := rfl

theorem decode_mixed :
    (Decoder.list literalDecoder).decode mixed = [(0,false),(0,true)] := by
  change (Decoder.list literalDecoder).decode (false :: (delimit [false,true] ++ [])) = _
  rw [second_clause]
  change (0,false) :: (frames _).map _ = _
  rw [frames_delimit_append,frames_nil,List.map_cons,List.map_nil]
  rfl

theorem after_marker (u v : List Bool) :
    mixed ∈ frames (dropDelimited (u ++ marker ++ v)) := by
  match u with
  | [] =>
    change mixed ∈ frames (false :: false :: (delimit mixed ++ v))
    rw [frames_of_ne_nil (by simp)]
    apply List.mem_cons_of_mem
    change mixed ∈ frames (false :: (delimit mixed ++ v))
    rw [frames_of_ne_nil (by simp)]
    apply List.mem_cons_of_mem
    change mixed ∈ frames (delimit mixed ++ v)
    rw [frames_delimit_append]
    exact List.mem_cons_self ..
  | false :: s =>
    change mixed ∈ frames (s ++ marker ++ v)
    rw [frames_of_ne_nil (by simp [marker])]
    exact List.mem_cons_of_mem _ (after_marker s v)
  | [true] =>
    change mixed ∈ frames (false :: (delimit mixed ++ v))
    rw [frames_of_ne_nil (by simp)]
    apply List.mem_cons_of_mem
    change mixed ∈ frames (delimit mixed ++ v)
    rw [frames_delimit_append]
    exact List.mem_cons_self ..
  | true :: _ :: s => exact after_marker s v

theorem not_single (u v : List Bool) :
    ¬ Singletons (cnfDecoder.decode (u ++ marker ++ v)) := by
  have hm : mixed ∈ frames (u ++ marker ++ v) := by
    rw [frames_of_ne_nil (by simp [marker])]
    exact List.mem_cons_of_mem _ (after_marker u v)
  have hc : [(0,false),(0,true)] ∈ cnfDecoder.decode (u ++ marker ++ v) := by
    change _ ∈ (frames _).map (Decoder.list literalDecoder).decode
    exact List.mem_map.mpr ⟨_,hm,decode_mixed⟩
  intro hs
  have hh := hs _ hc _ (List.mem_cons_self ..) (0,true) (by simp)
  exact Bool.false_ne_true (congrArg Prod.snd hh)

theorem marked_no (u v : List Bool) : u ++ marker ++ v ∉ sat.language := by
  rw [Description.accepts]
  rintro ⟨w,_,he⟩
  have hz : [] ∈ frames (u ++ marker ++ v) := by
    rw [List.append_assoc]
    exact run_reject u (delimit mixed ++ v)
  exact Bool.false_ne_true ((rejected hz w).symm.trans he)

theorem marked_yes {b : ℕ} (u v : List Bool)
    (hl : max 100 b < (u ++ marker ++ v).length) : u ++ marker ++ v ∈ (outside b).language := by
  rw [outside,preserve,adjusted_mem sat_length]
  intro h
  exfalso
  exact (not_single u v) (((cover_iff ..).mp h).resolve_left Bool.false_ne_true
    |>.resolve_left hl.not_ge)

theorem marked_all {b : ℕ} (u v w : List Bool)
    (hl : max 100 b < (u ++ marker ++ v).length) :
    (outside b).check (u ++ marker ++ v,w) = true := by
  have hz : [] ∈ frames (u ++ marker ++ v) := by
    rw [List.append_assoc]
    exact run_reject u (delimit mixed ++ v)
  have h : cover (fun _ => false) (max 100 b) (u ++ marker ++ v) = false := by
    rw [Bool.eq_false_iff,ne_eq,cover_iff]
    exact fun h => (not_single u v) ((h.resolve_left Bool.false_ne_true).resolve_left hl.not_ge)
  rw [outside,preserve,adjust_check,change,h,rejected hz,rejected hz]
  rfl

def clear (n : ℕ) := univ.filter fun x : BitString n =>
  ¬ ∃ u v, List.ofFn x = u ++ marker ++ v

def equalAnswers (D : Description) (n : ℕ) := univ.filter fun x : BitString n =>
  (List.ofFn x ∈ D.language ↔ List.ofFn x ∈ sat.language)

theorem outside_clear {b : ℕ} (hn : max 100 b < n) :
    equalAnswers (outside b) n ⊆ clear n := by
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rintro ⟨u,v,he⟩
  have h := (mem_filter.mp hx).2
  rw [he] at h
  exact marked_no u v (h.mp (marked_yes _ _ (by rw [← he,List.length_ofFn];exact hn)))

def cut (x : BitString (16+n)) : BitString 16 × BitString n :=
  (x ∘ Fin.castAdd n,x ∘ Fin.natAdd 16)

theorem cut_eq (x : BitString (16+n)) :
    List.ofFn x = List.ofFn (cut x).1 ++ List.ofFn (cut x).2 :=
  List.ofFn_add

theorem cut_injective : Function.Injective (@cut n) := by
  intro x y he
  apply List.ofFn_injective
  rw [cut_eq x,cut_eq y,he]

theorem clear_step (n : ℕ) : (clear (16+n)).card ≤ (2^16 - 1) * (clear n).card := by
  let z := Anchor.bits marker marker_length
  let E := (univ.erase z) ×ˢ clear n
  have hm : Set.MapsTo (@cut n) (clear (16+n)) E := by
    intro x hx
    have h := (mem_filter.mp hx).2
    rw [cut_eq] at h
    refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    · intro he
      exact h ⟨[],List.ofFn (cut x).2,by
        rw [he,show List.ofFn z = marker from Anchor.bits_word ..,List.nil_append]⟩
    rintro ⟨u,v,he⟩
    exact h ⟨List.ofFn (cut x).1 ++ u,v,by rw [he]; simp [List.append_assoc]⟩
  have hc := card_le_card_of_injOn _ hm cut_injective.injOn
  simpa only [E,card_product,card_erase_of_mem (mem_univ z),card_univ,
    BitString,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using hc

theorem clear_bound (j r : ℕ) :
    (clear (16*j+r)).card ≤ (2^16 - 1)^j * 2^r := by
  induction j with
  | zero =>
    simp only [pow_zero,one_mul]
    exact (card_le_univ _).trans (by simp [BitString])
  | succ j ih =>
    rw [show 16*(j+1)+r = 16+(16*j+r) by omega,pow_succ',mul_assoc]
    exact (clear_step _).trans (Nat.mul_le_mul_left _ ih)

theorem equal_bound {b : ℕ} (hn : max 100 b < n) :
    (equalAnswers (outside b) n).card ≤ (2^16-1)^(n/16) * 2^(n%16) := by
  apply (card_le_card (outside_clear hn)).trans
  have h := clear_bound (n/16) (n%16)
  rw [show 16*(n/16) + n%16 = n by omega] at h
  exact h

end Orientation

end PrefixGeometry

end QGCT.Cycles
