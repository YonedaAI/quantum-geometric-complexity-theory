module

public import QGCT.Cycles.SatCloudWidth
public import QGCT.Cycles.SatSupport

/-!
# Exact monochromatic obstruction for the relay's tagged copies

A single negative word in the more frequent color suffices. Failure
forces a unique dark color and strict separation by every tagged
majority at the chosen length.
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

open QGCT.Relay (tag)
variable {m : ℕ}

def NegativeColor (f : Word → Bool) (n : ℕ) (b : Bool) :=
  ∃ y : Word, y.length = n ∧ y ∉ sat.language ∧ f y = b

def Reflects (f : Word → Bool) (n : ℕ) :=
  ∀ x : Word, x.length = n → NegativeColor f n (f x)

theorem mixed_iff (f : Word → Bool) (m q : ℕ) :
    Mixed f m q ↔ ∃ x : Word, x.length = m ∧ x ∈ sat.language ∧
      ∃ b, NegativeColor f (QGCT.Relay.width m) b ∧
        q < (population q (fun j => f (tag x j)) b).card := by
  constructor
  · rintro ⟨x,y,S,hx,hy,hp,hn,hs,h⟩
    refine ⟨x,hx,hp,f y,⟨y,hy,hn,rfl⟩,hs.trans_le (card_le_card ?_)⟩
    intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr (h j hj).1,(h j hj).2⟩
  rintro ⟨x,hx,hp,_,⟨y,hy,hn,rfl⟩,hs⟩
  exact ⟨x,y,_,hx,hy,hp,hn,hs,fun j hj =>
    ⟨mem_range.mp (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩⟩

theorem mixed_of_reflection {x : Word} (hx : x.length = m) (hp : x ∈ sat.language)
    (h : ∀ j, NegativeColor f (QGCT.Relay.width m) (f (tag x j))) (q : ℕ) :
    Mixed f m q := by
  obtain ⟨b,hb⟩ := popular q (fun j => f (tag x j))
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.zero_le q |>.trans_lt hb)
  have hj' := h j
  have hc : f (tag x j) = b := (mem_filter.mp hj).2
  rw [hc] at hj'
  exact (mixed_iff ..).mpr ⟨x,hx,hp,b,hj',hb⟩

theorem Reflects.mixed (h : Reflects f (QGCT.Relay.width m)) (hm : 2 ≤ m) (q : ℕ) :
    Mixed f m q := by
  obtain ⟨x,hx,hp⟩ := QGCT.Relay.positive hm
  exact mixed_of_reflection hx hp (fun j => h _ (by rw [tag_length,hx])) q

theorem no_mixed_iff (f : Word → Bool) (hm : 2 ≤ m) (q : ℕ) :
    ¬ Mixed f m q ↔ ∃ b : Bool,
      (∀ y : Word, y.length = QGCT.Relay.width m → y ∉ sat.language → f y = b) ∧
      (∀ x : Word, x.length = m → x ∈ sat.language →
        (population q (fun j => f (tag x j)) b).card ≤ q) := by
  constructor
  · intro h
    obtain ⟨x,hx,hp⟩ := QGCT.Relay.positive hm
    obtain ⟨c,hc⟩ := popular q (fun j => f (tag x j))
    have hn : ¬ NegativeColor f (QGCT.Relay.width m) c :=
      fun he => h ((mixed_iff ..).mpr ⟨_,hx,hp,c,he,hc⟩)
    have hb (y : Word) (hy : y.length = QGCT.Relay.width m) (hd : y ∉ sat.language) :
        f y = !c := Bool.eq_not_of_ne fun he => hn ⟨y,hy,hd,he⟩
    refine ⟨!c,hb,fun z hz ht => le_of_not_gt (fun he => h ((mixed_iff ..).mpr ?_))⟩
    obtain ⟨hu,hv⟩ := tag_at (m := m) (by omega)
    exact ⟨z,hz,ht,!c,⟨_,hu,hv,hb _ hu hv⟩,he⟩
  rintro ⟨b,hb,hp⟩ h
  obtain ⟨x,hx,hh,_,⟨y,hy,hn,rfl⟩,he⟩ := (mixed_iff ..).mp h
  rw [hb y hy hn] at he
  exact (hp x hx hh).not_gt he

def MoveToFront (f : Word → Bool) (n : ℕ) :=
  ∀ x : Word, x.length = n → false ∈ x →
    ∃ y : Word, (false :: y).length = n ∧ f (false :: y) = f x

theorem starts_dark (y : Word) : false :: y ∉ sat.language := by
  rw [Description.accepts]
  rintro ⟨w,_,hw⟩
  exact Bool.false_ne_true ((PrefixGeometry.rejected (PrefixGeometry.empty_frame _) w).symm.trans hw)

theorem MoveToFront.mixed (h : MoveToFront f (QGCT.Relay.width m)) (hm : 2 ≤ m) (q : ℕ) :
    Mixed f m q := by
  obtain ⟨x,hx,hp⟩ := QGCT.Relay.positive hm
  refine mixed_of_reflection hx hp (fun j => ?_) q
  have hz : false ∈ tag x j := by
    rw [tag,fields,List.mem_append]
    left
    exact List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),by simp [field,delimit]⟩
  obtain ⟨y,hy,he⟩ := h _ (by rw [tag_length,hx]) hz
  exact ⟨_,hy,starts_dark y,he⟩

theorem mixed_rotation (h : ∀ u v : Word, (u ++ false :: v).length = QGCT.Relay.width m →
    f (false :: v ++ u) = f (u ++ false :: v)) (hm : 2 ≤ m) (q : ℕ) : Mixed f m q := by
  apply MoveToFront.mixed _ hm
  intro x hx hz
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hz
  exact ⟨v ++ u,by simp at hx ⊢;omega,h u v hx⟩

end CloudGeometry

end QGCT.Cycles
