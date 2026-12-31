module

public import QGCT.Consistency.NegativeTape

/-!
# Most columns have many independent sources of the same answer

The graph of double coincidences has small independence number.
A maximal independent set among the low-degree columns covers all
those columns. Both mixed outputs agree with the corresponding
diagonal reports, so either input orientation can be used later.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Messages

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}


variable {w : Word} {R : Finset (Name d)} {L : Word → Word} {i l : Name d}

def Twins (L : Word → Word) (w : Word) (p : ℕ) (i l : Name d) :=
  L (entry w p i l) = L (entry w p l l) ∧ L (entry w p l i) = L (entry w p i i)

theorem Twins.symm (H : Twins L w p i l) : Twins L w p l i := ⟨H.2,H.1⟩

def peers (L : Word → Word) (w : Word) (p : ℕ) (R : Finset (Name d)) (l : Name d) :=
  R.filter fun i => i ≠ l ∧ Twins L w p i l

def thin (L : Word → Word) (w : Word) (p : ℕ) (R : Finset (Name d)) (q : ℕ) :=
  R.filter fun l => (peers L w p R l).card < q

theorem cover (L : Word → Word) (w : Word) (p : ℕ) (V : Finset (Name d)) :
    ∃ A ⊆ V, Separates L w p A ∧ V ⊆ A.biUnion (fun i => insert i (peers L w p V i)) := by
  have he : ∅ ∈ V.powerset.filter (Separates L w p) :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Separates]⟩
  obtain ⟨A,ha,hm⟩ := exists_max_image _ card ⟨∅,he⟩
  obtain ⟨hv,hs⟩ := mem_filter.mp ha
  have hv := mem_powerset.mp hv
  refine ⟨A,hv,hs,?_⟩
  intro l hl
  by_contra hn
  have hd : l ∉ A := fun h => hn (mem_biUnion.mpr ⟨l,h,mem_insert_self _ _⟩)
  have hx (i : Name d) (hi : i ∈ A) (ht : Twins L w p l i) : l = i := by
    by_contra h
    exact hn (mem_biUnion.mpr ⟨i,hi,mem_insert_of_mem (mem_filter.mpr ⟨hl,h,ht⟩)⟩)
  have hu : Separates L w p (insert l A) := by
    intro i hi j hj h₁ h₂
    rcases mem_insert.mp hi with rfl|hi' <;> rcases mem_insert.mp hj with rfl|hj'
    · rfl
    · exact hx j hj' ⟨h₁,h₂⟩
    · exact (hx i hi' ⟨h₂,h₁⟩).symm
    exact hs _ hi' _ hj' h₁ h₂
  have hh := hm (insert l A) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hl hv),hu⟩)
  rw [card_insert_of_notMem hd] at hh
  omega

theorem Cheap.thin_le (H : Cheap L n K b t) (he : w.length + span d p = n)
    (hd : ∀ i : Name d, entry w p i i ∉ Prefix.sat.language)
    (ht : t < 8*(h*(h-1))) (R : Finset (Name d)) (q : ℕ) :
    (thin L w p R q).card ≤ (2^(h+(b+K))-1)*q := by
  obtain ⟨A,ha,hv,hc⟩ := cover L w p (thin L w p R q)
  have hb : A.card ≤ 2^(h+(b+K))-1 := by
    have := H.sparse he hd hv ht
    omega
  refine (card_le_card hc).trans (le_trans ?_ (Nat.mul_le_mul_right q hb))
  apply card_biUnion_le_card_mul
  intro i hi
  have hx : peers L w p (thin L w p R q) i ⊆ peers L w p R i :=
    fun _ hj => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
  exact (card_insert_le _ _).trans (Nat.succ_le_of_lt
    ((card_le_card hx).trans_lt (mem_filter.mp (ha hi)).2))

end QGCT.Consistency.Messages
