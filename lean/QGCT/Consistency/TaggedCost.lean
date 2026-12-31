module

public import QGCT.Consistency.TaggedRows

/-!
# A lower bound on all edits, summed over the witness tags

If filtering out the exceptional words removes every opposite
pair from one tag, almost every column there needs to be touched.
A single edit cannot touch two tags.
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


variable {u : BitString r} {E : Finset Word} {L : Word → Word}

theorem Cheap.dark (H : Cheap L n K b t) (ha : extent r+80+span d p = n)
    (hd : r.size+3 ≤ d) (ht : t < 8*(h*(h-1))) (hu : u ∉ lit L n r E) :
    2^d + 1 - 2^(h+(b+K)) ≤ (stripped E u).card := by
  let R := (univ : Finset (Name d)) \ damaged (stripped E u) p univ
  have he : (Locks.code u ++ top).length + span d p = n := by
    rw [List.length_append,Locks.code_size,top_size,ha]
  have hn (i : Name d) : entry (Locks.code u ++ top) p i i ∉ Prefix.sat.language :=
    fun hh => (compared u hd p i i).mp hh rfl
  have hs : Separates L (Locks.code u ++ top) p R :=
    fun _ _ _ hl he _ => of_not_not (fun hi => hu (rivals ha hd hi (mem_sdiff.mp hl).2 he))
  have hv := H.sparse he hn hs ht
  have hw := card_sdiff_add_card_eq_card (show damaged (stripped E u) p
    (univ : Finset (Name d)) ⊆ univ from subset_univ _)
  change R.card + _ = _ at hw
  rw [card_univ,show Fintype.card (Name d) = 2^d by simp [Name]] at hw
  have hg := damaged_le (stripped E u) p (univ : Finset (Name d))
  omega

theorem Cheap.edits (H : Cheap L n K b t) (ha : extent r+80+span d p = n)
    (hd : r.size+3 ≤ d) (ht : t < 8*(h*(h-1))) (E : Finset Word) :
    (2^r - (lit L n r E).card) * (2^d+1 - 2^(h+(b+K))) ≤ E.card := by
  let U := (lit L n r E)ᶜ
  have hc : U.card = 2^r - (lit L n r E).card := by
    rw [show U = _ from rfl,card_compl,BitString.card]
  rw [← hc,← smul_eq_mul,← sum_const]
  exact (sum_le_sum (fun _ hu => H.dark ha hd ht (mem_compl.mp hu))).trans (counted E U)

theorem Cheap.dark_cost (H : Cheap L n K b t) (ha : extent r+16*r.size+331 ≤ n)
    (ht : 32*t < (n-extent r-299-16*(b+K+1))^2) (E : Finset Word) :
    (2^r - (lit L n r E).card) * (2^((n-299-extent r)/16)+1) ≤ E.card := by
  obtain ⟨d,p,hs⟩ := Frame.every_length (show 315 ≤ n-extent r by omega)
  have hw := hs.dense
  have he := hs.placed
  obtain ⟨hi,hb⟩ := hs.threshold ht
  apply le_trans _ (H.edits (d := d) (p := p) (r := r) (by omega) (by omega) hb E)
  apply Nat.mul_le_mul_left
  have hv : 2^((n-299-extent r)/16) ≤ 2^(d-1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hu : 2^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]
  rw [show d-(b+K+1)+(b+K) = d-1 by omega]
  omega

end QGCT.Consistency.Messages
