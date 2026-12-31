module

public import QGCT.Quantum.CliffSingle

/-!
# The two parents of a two-user terminal
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π}
    {i : Fin n} {g h q u v : Fin C.size} {Y : Finset (Fin C.size)} {T : Finset (Fin n)} {e : ℕ}
    {U V L : Finset (Fin C.size)} {r s : Fin C.size} {F : Finset (Fin C.size)}

open scoped Classical

namespace Tip

variable (a : D.Tip k P X Y T U V F v)

include a

lemma parent (hc : (D.exits v).card = 2) (hg : g ∈ U ∪ V) (he : v ∈ D.exits g) :
    g ∈ V ∧ 2 ≤ (D.exits g).card := by
  have h₂ : 2 ≤ (D.exits g).card := by
    by_contra! h
    exact a.private_child hc hg he (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr he) (by rw [card_singleton];omega)).symm
  refine ⟨(mem_union.mp hg).resolve_left ?_,h₂⟩
  intro h
  obtain ⟨_,_,hh⟩ := a.next h
  rw [hh,card_singleton] at h₂
  omega

lemma others (hc : (D.exits v).card = 2) (hq : q ∈ V) (hu : u ∈ V)
    (ne : q ≠ u) (e₁ : v ∈ D.exits q) (e₂ : v ∈ D.exits u)
    (hr : r ∈ V) (hr₁ : r ≠ q) (hr₂ : r ≠ u) (hr₃ : r ≠ v) : (D.exits r).card ≤ 1 := by
  by_contra! hn
  let L := ({r,q,u,v} : Finset _)
  have hsub : L ⊆ V := insert_subset hr (insert_subset hq (insert_subset hu
    (singleton_subset_iff.mpr a.last)))
  have h₁ : L.card = 4 := by simp [L,ne,(exit_lt e₁).ne,(exit_lt e₂).ne,hr₁,hr₂,hr₃]
  have ht (g) (hg : g ∈ V) :
      1 + (if g ∈ L then 1 else 0) ≤ (D.exits g).card := by
    split
    · rename_i hL
      have := (a.parent hc (mem_union_right _ hq) e₁).2
      have := (a.parent hc (mem_union_right _ hu) e₂).2
      simp only [L,mem_insert,mem_singleton] at hL
      rcases hL with rfl|rfl|rfl|rfl <;> omega
    obtain ⟨s,hs⟩ := a.exit (a.clear hg)
    exact card_pos.mpr ⟨s,hs⟩
  have hs := sum_le_sum ht
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at hs
  have hl : V.filter (· ∈ L) = L := by
    ext g
    exact mem_filter.trans (and_iff_right_of_imp fun h => hsub h)
  rw [hl,h₁,a.five] at hs
  have := a.exits_bound
  have := a.perimeter_bound
  have := a.few
  omega

lemma single_parent (hc : (D.exits v).card = 2) (hq : q ∈ V) (hu : u ∈ V)
    (ne : q ≠ u) (e₁ : v ∈ D.exits q) (e₂ : v ∈ D.exits u)
    (hg : g ∈ V) : (D.exits g ∩ V).card ≤ 1 := by
  have hi : (V.erase v).card = 4 := by rw [card_erase_of_mem a.last,a.five]
  have hv : (D.exits v ∩ V).card = 0 := by
    apply card_eq_zero.mpr
    exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ h e =>
      a.below_clear e (a.fresh (a.top h)))
  have hsum := D.incidence V (a.middle.trans sdiff_subset)
  rw [show ∑ g ∈ V, (D.contacts V g).card = 4 from a.four,
    ← add_sum_erase _ _ a.last,hv,zero_add] at hsum
  have h (r) (hr : r ∈ V.erase v) : 1 ≤ (D.exits r ∩ V).card := by
    obtain ⟨hn,hr⟩ := mem_erase.mp hr
    by_cases h₁ : r = q
    · subst r
      exact card_pos.mpr ⟨_,mem_inter.mpr ⟨e₁,a.last⟩⟩
    by_cases h₂ : r = u
    · subst r
      exact card_pos.mpr ⟨_,mem_inter.mpr ⟨e₂,a.last⟩⟩
    exact card_pos.mpr (a.lone hr (a.others hc hq hu ne e₁ e₂ hr h₁ h₂ hn))
  by_contra! hbad
  have hn : g ≠ v := fun e => by subst g;omega
  have hh := sum_lt_sum h ⟨_,mem_erase.mpr ⟨hn,hg⟩,hbad⟩
  rw [sum_const,smul_eq_mul,mul_one,hi,hsum] at hh
  omega

lemma other_port (hc : (D.exits v).card = 2) (hq : q ∈ V) (hu : u ∈ V)
    (ne : q ≠ u) (e₁ : v ∈ D.exits q) (e₂ : v ∈ D.exits u) :
    ∃ g ∈ D.perimeter k X Y V, g ∈ D.exits q := by
  by_contra! hn
  have h : D.exits q ⊆ V := fun _ h =>
    (mem_union.mp (a.next_layer hq h)).resolve_left fun e => hn _ e h
  have hh := a.single_parent hc hq hu ne e₁ e₂ hq
  rw [inter_eq_left.mpr h] at hh
  have := (a.parent hc (mem_union_right _ hq) e₁).2
  omega

end Tip

end QGCT.Quantum.Residual.Frame
