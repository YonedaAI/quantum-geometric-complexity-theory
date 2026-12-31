module

public import QGCT.Gap.GuardDomain

/-!
# Restoring the gates outside the main output cone

The trimmed network uses a subset of the original
vertices. Add its complement in dependency order.
Record the exact difference of the two inversion
budgets so that no shared polarity is charged twice.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate ExactOr
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost


variable {T : Scheme D} {L : Finset (Wire n)}

theorem trim_sub (P : Drawing A) (hr : f ∈ P.all) :
    ∃ T : Drawing A, T.Trimmed f ∧ T.gates ⊆ P.gates := by
  let ok (G : Finset (Wire n)) := f ∈ base n ∪ G ∧
    ∀ z ∈ G, ∀ x ∈ P.args z, x ∈ base n ∪ G
  let B := P.gates.powerset.filter ok
  have hm : P.gates ∈ B := mem_filter.mpr
    ⟨mem_powerset.mpr Finset.Subset.rfl,hr,fun _ hz _ hx => P.source hz hx⟩
  obtain ⟨G,hg,hl⟩ := B.exists_min_image Finset.card ⟨_,hm⟩
  obtain ⟨hs,ho,hu⟩ := mem_filter.mp hg
  have hs' := mem_powerset.mp hs
  let T : Drawing A := ⟨G,P.args,P.rank,fun _ h => P.fresh _ (hs' h),
    fun z h x hx => ⟨hu z h x hx,P.lower (hs' h) hx⟩,fun _ h => P.valid _ (hs' h)⟩
  refine ⟨T,⟨ho,fun x hx hn => ?_⟩,hs'⟩
  change x ∈ G at hx
  change ∃ z ∈ G, x ∈ P.args z
  by_contra! hh
  have keep (u) (hu : u ∈ base n ∪ G) (he : u ≠ x) : u ∈ base n ∪ G.erase x :=
    mem_union.mpr ((mem_union.mp hu).imp_right (fun hy => mem_erase.mpr ⟨he,hy⟩))
  have ht : G.erase x ∈ B := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs'),
      keep _ ho hn.symm,fun z hz y hy => ?_⟩
    have hz' := (mem_erase.mp hz).2
    exact keep _ (hu z hz' y hy) (fun he => hh z hz' (he ▸ hy))
  exact (card_lt_card (erase_ssubset hx)).not_ge (hl _ ht)

theorem Holds.add (h : Holds ρ A b Q G) (hs : Actual P A) (hl : L ⊆ P.gates)
    (hc : ∀ z ∈ L, ∀ x ∈ P.args z, x ∈ G ∪ L) :
    ∃ j, ∃ V : Program signature r j, available interpretation Q ⊆ available interpretation V ∧
      Holds ρ A b V (G ∪ L) ∧
      j + Q.cost bcost ≤ m + V.cost bcost + ∑ z ∈ L, A.due ρ z ∧
      V.cost bcost ≤ Q.cost bcost + L.card := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    rcases L.eq_empty_or_nonempty with rfl|he
    · exact ⟨_,Q,Set.Subset.rfl,by simpa using h,by simp,by simp⟩
    obtain ⟨z,hz,hm⟩ := L.exists_max_image P.rank he
    have hh (x) (hx : x ∈ L) (w) (hw : w ∈ P.args x) : w ∈ G ∪ L.erase z := by
      have hn : w ≠ z := fun he => (P.lower (hl hx) hw).not_ge
        ((hm _ hx).trans (congrArg P.rank he.symm).le)
      exact mem_union.mpr ((mem_union.mp (hc _ hx _ hw)).imp_right
        (fun ha => mem_erase.mpr ⟨hn,ha⟩))
    obtain ⟨i,U,hU,hu,hi,hi'⟩ := ih (L.erase z) (erase_ssubset hz)
      ((erase_subset _ _).trans hl) (fun x hx => hh x (mem_erase.mp hx).2)
    obtain ⟨j,V,hV,hv,hj,hj'⟩ := hu.step hs (hl hz) (hh _ hz)
    rw [← union_insert,insert_erase hz] at hv
    have ht := sum_erase_add L (A.due ρ) hz
    have hn := card_erase_add_one hz
    exact ⟨j,V,hU.trans hV,hv,by omega,by omega⟩

theorem all_sub (ht : T.gates ⊆ P.gates) : T.all ⊆ P.all :=
  union_subset_union Finset.Subset.rfl ht

theorem Holds.rebuild (h : Holds ρ A b Q T.all) (hs : Actual P A) (ht : T.gates ⊆ P.gates) :
    ∃ j, ∃ V : Program signature r j, available interpretation Q ⊆ available interpretation V ∧
      Holds ρ A b V P.all ∧
      j + Q.cost bcost + A.fees ρ T ≤ m + V.cost bcost + A.fees ρ P ∧
      V.cost bcost + T.gates.card ≤ Q.cost bcost + P.gates.card := by
  let L := P.gates \ T.gates
  have he : T.all ∪ L = P.all := by
    unfold Net.all L
    rw [union_assoc,union_sdiff_of_subset ht]
  have hl : L ⊆ P.gates := sdiff_subset
  obtain ⟨j,V,hV,hv,hb,hc⟩ := h.add hs hl (fun z hz x hx => he.symm ▸ P.source (hl hz) hx)
  rw [he] at hv
  have hi : L.card + T.gates.card = P.gates.card := card_sdiff_add_card_eq_card ht
  have hu : (∑ x ∈ L, A.due ρ x) + A.fees ρ T = A.fees ρ P := by
    rw [Book.fees_split,Book.fees_split]
    have hq : (∑ x ∈ L, A.due ρ x) + (∑ x ∈ T.gates, A.due ρ x) =
        ∑ x ∈ P.gates, A.due ρ x := sum_sdiff ht
    omega
  exact ⟨j,V,hV,hv,by omega,by omega⟩

end QGCT.Gap.PairTests.Isolation.Guard
