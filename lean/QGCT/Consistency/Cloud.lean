module

public import QGCT.Consistency.Labels

/-!
# An unconditional cloud for a one-bit preprocessor

One representative per tag suffices. The positive comparisons can
depend arbitrarily on the tag. Distinct tags already force disjoint
sets of witnesses, independent of the choice of these comparisons.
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

variable {t : ℕ}

theorem pigeonhole {A : Finset (BitString r)} (h : ∀ u ∈ A, Matched f u m)
    (ht : 2*t ≤ A.card) (hp : 0 < t) :
    Nonempty (Relay.Cloud f m t) := by
  have hh (u : ↥A) := h u.val u.property
  choose x y hx hy hon hoff hl using hh
  let key (u : ↥A) := f (code u.val ++ x u)
  have hs : (univ : Finset Bool).card * t ≤ (univ : Finset ↥A).card := by simpa using ht
  obtain ⟨b,_,hb⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := key) (fun _ _ => mem_univ _) univ_nonempty hs
  let B := univ.filter fun u => key u = b
  have he : Nonempty (Fin t ↪ ↥B) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact hb)
  let g := he.some
  let i : Fin t := ⟨0,hp⟩
  have hk (j) : f (code (g j).val.val ++ x (g j).val) = b :=
    (mem_filter.mp (g j).property).2
  refine ⟨code (g i).val.val ++ y (g i).val,
    fun j => code (g j).val.val ++ x (g j).val,hy _,fun j => hx _,hoff _,fun j => hon _,
    fun j => (hk j).trans ((hk i).symm.trans (hl _)),?_⟩
  intro a b w ha hb
  exact g.injective (Subtype.ext (Subtype.ext (orthogonal ha hb)))

theorem cloud (hr : 1 ≤ r) (hm : extent r + 16*r.size + 331 ≤ m)
    (hb : 32*price {w | f w = true} m < (m-extent r-299)^2) :
    Nonempty (Relay.Cloud f m (2^(r-1))) := by
  apply pigeonhole (A := univ) (fun u _ => all_tags hm hb u) _ (Nat.two_pow_pos _)
  rw [card_univ,BitString.card,mul_comm,← pow_succ,Nat.sub_add_cancel hr]

theorem price_or_cloud (f : Word → Bool) (hr : 1 ≤ r)
    (hm : extent r + 16*r.size + 331 ≤ m) :
    (m-extent r-299)^2 ≤ 32*price {w | f w = true} m ∨
      Nonempty (Relay.Cloud f m (2^(r-1))) :=
  or_iff_not_imp_left.mpr fun hn => cloud hr hm (lt_of_not_ge hn)

open QGCT.Sight

def AssistedAt (f : Word → Bool) (m t : ℕ) := ∀ b : Bool,
  ∃ (Z : Type) (_ : Fintype Z) (D : Process (BitString m) Z),
    D.steps ≤ t ∧ Relay.Accurate f b D

theorem tradeoff (hr : 1 ≤ r) (hm : extent r + 16*r.size + 331 ≤ m)
    (ha : AssistedAt f m t) :
    (m-extent r-299)^2 ≤ 32*price {w | f w = true} m ∨ 2^(r-1) ≤ 36*t^2 := by
  rcases price_or_cloud f hr hm with hu|hh
  · exact Or.inl hu
  obtain ⟨C⟩ := hh
  obtain ⟨Z,hZ,D,ht,hd⟩ := ha (f C.base)
  exact Or.inr ((C.energy D hd).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht 2)))

theorem preprocessing [Finite Q] (H : Computes M f m T S) (hr : 1 ≤ r)
    (hm : extent r + 16*r.size + 331 ≤ m) (ha : AssistedAt f m t) :
    (m-extent r-299)^2 ≤ 32*(costBits k Q T S*T) ∨ 2^(r-1) ≤ 36*t^2 := by
  have hu : price {w | f w = true} m ≤ costBits k Q T S*T := by
    apply price_le.mpr
    refine ⟨k,Q,inferInstance,M,T,S,?_,le_rfl⟩
    intro x hx
    cases he : f x <;> simpa [indicator,he] using H x hx
  exact (tradeoff hr hm ha).imp_left (fun h => h.trans (Nat.mul_le_mul_left _ hu))


end Locks

end QGCT.Consistency
