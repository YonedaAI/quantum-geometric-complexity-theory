module

public import QGCT.Gap.Pointed

/-!
# Budgeting coverage and distinguished outputs

A unary gate can expose at most the least previously uncovered
coordinate. A binary gate can merge at most two unpaid minima.
When a distinguished output is created, every active coordinate
is already covered by an input. This leaves its gate budget free.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Pointed

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

open Slices.Support (Uses)

variable {H : Set (Fin n)} {x : BitString n} {a : Bool} {g h : BooleanFunction n} {i j : Fin n}

def fee (H : Set (Fin n)) (x : BitString n) (a : Bool) (f : BooleanFunction n) :=
  if Mark H x a f then 1 else 0

theorem marked_step (S : Pool n) (f : BooleanFunction n) :
    (marked H x a (insert f S)).card ≤ (marked H x a S).card + fee H x a f := by
  by_cases hm : Mark H x a f
  · rw [fee,ite_eq_left hm]
    apply le_trans _ (card_insert_le f (marked H x a S))
    apply card_le_card
    intro g hg
    obtain ⟨hg,hh⟩ := mem_marked.mp hg
    exact mem_insert.mpr ((Set.mem_insert_iff.mp hg).imp_right fun he => mem_marked.mpr ⟨he,hh⟩)
  rw [fee,ite_eq_right hm,add_zero]
  apply card_le_card
  intro g hg
  obtain ⟨hg,hh⟩ := mem_marked.mp hg
  rcases hg with rfl|hg
  · exact (hm hh).elim
  exact mem_marked.mpr ⟨hg,hh⟩

theorem first (hf : f ∈ S) (hs : Special H x a f) (hi : Hits H x a f i) :
    i ∈ covered H x a S := mem_covered.mpr ⟨f,hf,hi,.inl hs⟩

theorem later (hf : f ∈ S) (hi : Hits H x a f i) (hj : Hits H x a f j)
    (he : j < i) : i ∈ covered H x a S :=
  mem_covered.mpr ⟨f,hf,hi,.inr ⟨j,he,hj⟩⟩

theorem fresh (hi : i ∈ covered H x a (insert h S) \ covered H x a S) :
    Carries H x a h i ∧ i ∉ covered H x a S := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
  obtain ⟨f,hf,hc⟩ := mem_covered.mp hi
  rcases hf with rfl|hf
  · exact ⟨hc,hn⟩
  exact (hn (mem_covered.mpr ⟨f,hf,hc⟩)).elim

def Budget (H : Set (Fin n)) (x : BitString n) (a : Bool) (S : Pool n)
    (h : BooleanFunction n) := (covered H x a (insert h S)).card + fee H x a h ≤
      (covered H x a S).card + 1

theorem budget_of_marked (hm : Mark H x a h)
    (hc : ∀ i, Hits H x a h i → i ∈ covered H x a S) : Budget H x a S h := by
  unfold Budget fee
  rw [ite_eq_left hm]
  apply Nat.add_le_add_right
  apply card_le_card
  intro i hi
  by_contra hn
  exact hn (hc i (fresh (mem_sdiff.mpr ⟨hi,hn⟩)).1.1)

theorem budget_of_unmarked (hm : ¬ Mark H x a h)
    (hc : ∀ i j, i < j → Carries H x a h i → Carries H x a h j →
      i ∈ covered H x a S ∨ j ∈ covered H x a S) : Budget H x a S h := by
  have hx : (covered H x a (insert h S) \ covered H x a S).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨ui,ni⟩ := fresh hi
    obtain ⟨uj,nj⟩ := fresh hj
    rcases lt_trichotomy i j with he|he|he
    · exact (nj ((hc i j he ui uj).resolve_left ni)).elim
    · exact he
    exact (ni ((hc j i he uj ui).resolve_left nj)).elim
  unfold Budget fee
  rw [ite_eq_right hm,add_zero,add_comm]
  exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hx _)

theorem unary (hf : f ∈ S) (ht : ∀ i, Hits H x a h i → Hits H x a f i)
    (hm : Mark H x a h → Special H x a f) : Budget H x a S h := by
  by_cases he : Mark H x a h
  · exact budget_of_marked he (fun i hi => first hf (hm he) (ht i hi))
  exact budget_of_unmarked he (fun i j hij hi hj =>
    Or.inr (later hf (ht j hj.1) (ht i hi.1) hij))

theorem two (hf : f ∈ S) (hg : g ∈ S) (hi : i < j)
    (hc : Carries H x a h i) (hd : Carries H x a h j)
    (ht : ∀ u, Hits H x a h u → Hits H x a f u ∨ Hits H x a g u)
    (hs : Special H x a h → Special H x a f ∨ Special H x a g) :
    i ∈ covered H x a S ∨ j ∈ covered H x a S := by
  have hu := ht i hc.1
  have hv := ht j hd.1
  rcases hc.2 with he|⟨k,hk,hh⟩
  · rcases hs he with h'|h'
    · rcases hu with hu|hu
      · exact Or.inl (first hf h' hu)
      rcases hv with hv|hv
      · exact Or.inr (first hf h' hv)
      exact Or.inr (later hg hv hu hi)
    rcases hu with hu|hu
    · rcases hv with hv|hv
      · exact Or.inr (later hf hv hu hi)
      exact Or.inr (first hg h' hv)
    exact Or.inl (first hg h' hu)
  rcases ht k hh with hw|hw
  · rcases hu with hu|hu
    · exact Or.inl (later hf hu hw hk)
    rcases hv with hv|hv
    · exact Or.inr (later hf hv hw (hk.trans hi))
    exact Or.inr (later hg hv hu hi)
  rcases hu with hu|hu
  · rcases hv with hv|hv
    · exact Or.inr (later hf hv hu hi)
    exact Or.inr (later hg hv hw (hk.trans hi))
  exact Or.inl (later hg hu hw hk)

theorem binary (hf : f ∈ S) (hg : g ∈ S)
    (ht : ∀ i, Hits H x a h i → Hits H x a f i ∨ Hits H x a g i)
    (hs : Special H x a h → Special H x a f ∨ Special H x a g)
    (hm : Mark H x a h → ∀ i, Hits H x a h i →
      (Special H x a f ∧ Hits H x a f i) ∨ (Special H x a g ∧ Hits H x a g i)) :
    Budget H x a S h := by
  by_cases he : Mark H x a h
  · apply budget_of_marked he
    intro i hi
    rcases hm he i hi with ⟨sp,hu⟩|⟨sp,hu⟩
    · exact first hf sp hu
    exact first hg sp hu
  exact budget_of_unmarked he (fun _ _ hi hc hd => two hf hg hi hc hd ht hs)

end QGCT.Gap.Library.Pointed
