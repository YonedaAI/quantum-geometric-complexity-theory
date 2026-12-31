module

public import QGCT.Masking.QuerySignalSchedule

/-!
# Bounded orders can certify structure while adding only a bounded order budget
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
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

open Mixed (once)

variable {P : Prop} {L z : ℝ}


theorem depth_sup (U V : ℕ → Set ℕ) (n : ℕ) :
    Magnitude.depth (union U V) n = max (Magnitude.depth U n) (Magnitude.depth V n) := by
  have hm (T X : ℕ → Set ℕ) (ht : T n ⊆ X n) :
      Magnitude.depth T n ≤ Magnitude.depth X n := by
    rcases Nat.eq_zero_or_pos (Magnitude.depth T n) with hr|hr
    · rw [hr]; exact Nat.zero_le _
    obtain ⟨k,hk,he⟩ := Magnitude.attained hr
    have hu : Magnitude.depth T n ≤ n := Nat.findGreatest_le _
    exact (le_min hu hk).trans (Magnitude.le_extent (ht he))
  apply le_antisymm _ (max_le (hm _ _ Set.subset_union_left) (hm _ _ Set.subset_union_right))
  rcases Nat.eq_zero_or_pos (Magnitude.depth (union U V) n) with hr|hr
  · rw [hr]; exact Nat.zero_le _
  obtain ⟨k,hk,he⟩ := Magnitude.attained hr
  have hu : Magnitude.depth (union U V) n ≤ n := Nat.findGreatest_le _
  rcases he with he|he
  · exact (le_min hu hk).trans ((Magnitude.le_extent he).trans (le_max_left ..))
  exact (le_min hu hk).trans ((Magnitude.le_extent he).trans (le_max_right ..))

theorem bounded_add (hA : Base A) (hu : ∀ n, Magnitude.depth U n ≤ k) :
    Fits A (load (union U V)) ↔ Fits A (load V) := by
  rw [load_iff hA,load_iff hA]
  constructor
  · intro hh
    apply hh.mono (c := k+1)
    filter_upwards with n
    rw [depth_sup]
    have hn := hu n
    nlinarith [max_le (hn.trans (Nat.le_add_right k (Magnitude.depth V n)))
        (Nat.le_add_left (Magnitude.depth V n) k)]
  intro hh
  apply hh.mono (c := 1)
  filter_upwards with n
  rw [depth_sup,one_mul]
  exact Nat.succ_le_succ (le_max_right ..)

theorem bound_window (a α : ℝ) (c k : ℕ) (P : Prop) :
    ∀ n, Magnitude.depth (Mixed.admitted (window (fun _ => k) c P) (adjust α a)) n ≤ k := by
  intro n
  let W := Mixed.admitted (window (fun _ => k) c P) (adjust α a)
  change Magnitude.depth W n ≤ k
  rcases Nat.eq_zero_or_pos (Magnitude.depth W n) with hr|hr
  · rw [hr]; exact Nat.zero_le _
  obtain ⟨t,ht,_,⟨hd,_,_⟩,_⟩ := Magnitude.attained hr
  exact ht.trans ((Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans hd)

theorem Covered.everywhere (h : Covered X b M) (hl : α ≤ 1) (hw : Free.Window X)
    (hb : 0 < b) (he : b < 2) (r : ℕ) : Everywhere α r M := by
  obtain ⟨D,hd,c,hc⟩ := h.packing hl hw hb he
  obtain ⟨B,hB,hb'⟩ := hd.gaps r
  obtain ⟨p,hp,ht⟩ := radius_exponent c
  refine ⟨B,hB,p,hp,?_⟩
  filter_upwards [hb',hc,ht] with n hn hu hh
  have hv := hh _ hu
  exact (hn (fraction p n) (by omega)).mono (by omega)

end Coherent.Quotients.Fusion

end QGCT.Masking
