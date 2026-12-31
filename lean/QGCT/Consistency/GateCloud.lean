module

public import QGCT.Consistency.Near

/-!
# A gate-or-cloud dichotomy independent of any observer

If the entire SAT table cannot be recovered by one prefix
restriction and one optional negation, the preprocessing bit
itself already admits a cloud on at least half the tags.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Master

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter

theorem recover_or_mixed (f : Word → Bool) (u : BitString r) (hm : 2 ≤ m) (hr : r ≤ 2^m) :
    (∃ e, Recovers f m u e) ∨
      ∃ e, Dark f (length m r) e ∧ u ∈ errors f m r e := by
  by_cases hh : ∃ e, Dark f (length m r) e ∧ u ∈ errors f m r e
  · exact Or.inr hh
  obtain ⟨x,hx,hp⟩ := Relay.positive hm
  suffices h : Recovers f m u (!f (stamp m u ++ x)) from Or.inl ⟨_,h⟩
  intro y hy
  have hs : y ∉ Prefix.sat.language → f (stamp m u ++ y) ≠ f (stamp m u ++ x) := by
    intro h he
    exact hh ⟨_,⟨_,size _ hr hy,mt (transparent _ hy).mp h,he⟩,
      mem_filter.mpr ⟨mem_univ _,x,hx,hp,rfl⟩⟩
  let z := Relay.blank (length m r)
  have hz : Dark f (length m r) (f z) :=
    ⟨_,Relay.blank_length _,Relay.blank_no (by unfold length; omega),rfl⟩
  have hx' : f (stamp m u ++ x) ≠ f z :=
    fun he => hh ⟨_,hz,mem_filter.mpr ⟨mem_univ _,x,hx,hp,he⟩⟩
  have hy' : y ∈ Prefix.sat.language → f (stamp m u ++ y) ≠ f z :=
    fun h he => hh ⟨_,hz,mem_filter.mpr ⟨mem_univ _,y,hy,h,he⟩⟩
  have he (a b c : Bool) : a ≠ c → b ≠ c → b ≠ !a := by
    cases a <;> cases b <;> cases c <;> decide
  exact ⟨fun hp => he _ _ _ hx' (hy' hp),
    fun hn => of_not_not (fun hy => hn (Bool.eq_not_of_ne (hs hy)))⟩

theorem projection_or_cloud (f : Word → Bool) (hm : 2 ≤ m) (hr : r ≤ 2^m) :
    (∃ u : BitString r, ∃ e, Recovers f m u e) ∨
      ∃ q, 2^r ≤ 2*q ∧ Nonempty (Relay.Cloud f (length m r) q) := by
  by_cases he : ∃ u : BitString r, ∃ e, Recovers f m u e
  · exact Or.inl he
  right
  have h (u : BitString r) := (recover_or_mixed f u hm hr).resolve_left (fun h => he ⟨u,h⟩)
  choose e he hu using h
  let V (b : Bool) := univ.filter fun u => e u = b
  have hw : 2^r ≤ (V false).card + (V true).card := by
    have hs : univ ⊆ V false ∪ V true := by intro u _; simp [V]
    simpa only [card_univ,BitString.card] using (card_le_card hs).trans (card_union_le _ _)
  obtain ⟨b,hb⟩ : ∃ b, 2^r ≤ 2*(V b).card := by
    by_cases h : 2^r ≤ 2*(V false).card
    · exact ⟨false,h⟩
    exact ⟨true,by omega⟩
  have hp : 0 < (V b).card := by have := Nat.two_pow_pos r; omega
  obtain ⟨u,hv⟩ := card_pos.mp hp
  have hd : Dark f (length m r) b := (mem_filter.mp hv).2 ▸ he u
  have hi : V b ⊆ errors f m r b := fun v hv => (mem_filter.mp hv).2 ▸ hu v
  exact ⟨_,hb.trans (Nat.mul_le_mul_left _ (card_le_card hi)),lift hr hd⟩

theorem gate_or_cloud (f : Word → Bool) (hm : 2 ≤ m) (hr : r ≤ 2^m) :
    Centered.excess Prefix.sat.language m ≤ Centered.excess (language f) (length m r) + 3 ∨
      ∃ q, 2^r ≤ 2*q ∧ Nonempty (Relay.Cloud f (length m r) q) := by
  apply (projection_or_cloud f hm hr).imp_left
  rintro ⟨u,e,h⟩
  have hh := section_cost h
  rw [code_size u hr] at hh
  exact hh


end Master

end Locks

end QGCT.Consistency
