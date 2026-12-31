module

public import QGCT.Quantum.ContourJoint

/-!
# A strict estimate from all simultaneous assignments
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n K k P e : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}
    {Y H U V B F : Finset (Fin C.size)} {S T R E N : Finset (Fin n)}

open scoped Classical


variable {α : BitString n → Prop}

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F) (r : D.Readers k X Y)
include a

lemma tally (h : D.NoTrial k K e X Y) (hb : D.Bound K)
    (hn : N = D.exteriorPairs k X Y T V) (hne : N.Nonempty)
    (hS : S = (r.later F).image r.tag)
    (he : 5*T.card + 4*F.card ≤ e) : 5*N.card + 2 ≤ 3*S.card := by
  let E := T ∪ F.image r.tag
  let B := (U ∩ D.marks N) ∪ r.later F
  let G := D.marks (N ∪ S) ∪ B.biUnion D.exits
  let H := (U ∪ V ∪ F) ∪ G
  have hN : N ⊆ T := hn ▸ exterior_sub
  have hF : F.image r.tag ⊆ D.doubles k X Y :=
    image_subset_iff.mpr fun _ hg => r.raw _ (a.fresh hg)
  have hE : E ⊆ D.doubles k X Y := union_subset a.targets hF
  have hs : S ⊆ F.image r.tag := by rw [hS];exact image_mono _ (filter_subset _ _)
  have hD : Disjoint N (F.image r.tag) := by
    apply disjoint_left.mpr
    intro i hi h'
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h'
    exact a.no_return (hn ▸ hi) hq (r.reads _ (a.fresh hq)).left
  have h₁ : N ∪ S ⊆ E := union_subset_union hN hs
  have h₂ : B ⊆ D.frontline k X Y :=
    union_subset (inter_subset_left.trans a.direct) ((filter_subset _ _).trans a.fresh)
  have h₃ := a.raw_count (h₁.trans hE)
  rw [card_union_of_disjoint (hD.mono_right hs)] at h₃
  have h₄ : N ∪ S ⊆ B.image r.tag := by
    intro i hi
    rcases mem_union.mp hi with h'|h'
    · obtain ⟨g,hg,hr⟩ := a.represented (hN h')
      exact mem_image.mpr ⟨g,mem_union_left _ (mem_inter.mpr
        ⟨hg,mem_biUnion.mpr ⟨i,h',hr⟩⟩),r.identify a.toRegular (a.direct hg)
          (a.targets (hN h')) hr⟩
    rw [hS] at h'
    exact image_mono _ subset_union_right h'
  have h₅ := (card_le_card h₄).trans card_image_le
  rw [card_union_of_disjoint (hD.mono_right hs)] at h₅
  have h₆ : Disjoint (D.marks (N ∪ S)) (B.biUnion D.exits) := by
    apply disjoint_left.mpr
    intro q hq hh
    obtain ⟨g,hg,hr⟩ := mem_biUnion.mp hh
    exact (mem_sdiff.mp (a.toRules.external (h₂ hg) hr)).2 (marked_front (h₁.trans hE) hq)
  have h₇ : G.card = 2*(N.card+S.card)+(B.biUnion D.exits).card := by
    rw [show G = D.marks (N ∪ S) ∪ B.biUnion D.exits from rfl,
      card_union_of_disjoint h₆,h₃]
  have h₈ : ∀ g ∈ G, D.Clear Y g := by
    intro g hg
    rcases mem_union.mp hg with hg|hg
    · exact (safe_front (marked_front (h₁.trans hE) hg)).clear
    obtain ⟨q,hq,he⟩ := mem_biUnion.mp hg
    exact ((safe_front (h₂ hq)).step he).clear
  obtain ⟨j,hj,hj'⟩ := exists_max_image N D.marker hne
  have h₉ : D.marker j ∈ G := mem_union_left _ (mem_biUnion.mpr
    ⟨j,mem_union_left _ hj,a.earliest (a.targets (hN hj))⟩)
  obtain ⟨z,hz⟩ := r.assign (r.late_unique a.toRegular a.fresh)
  have count := a.exit_count h₂
  have h₁₀ : E.card ≤ T.card+F.card := (card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _)
  have h₁₁ : B.card ≤ T.card+F.card := by
    rw [a.total]
    exact (card_union_le _ _).trans (Nat.add_le_add (card_le_card inter_subset_left)
      (card_le_card (filter_subset _ _)))
  have h₁₂ : (U ∪ V).card ≤ 2*T.card := by
    rw [card_union_of_disjoint a.disjoint,a.total]
    have := a.width
    omega
  have h₁₃ : H.card ≤ e := (card_union_le _ _).trans
    ((Nat.add_le_add_right (card_union_le _ _) _).trans (by omega))
  have h₁₄ : G.card < 4*S.card := h.credit (E:=E) (H:=H) (U:=U ∪ V) a.toRegular hb
    (hs.trans subset_union_right) hE (mem_union_left _ (hN hj)) z h₉ h₈
    (fun _ h => a.light h) (by omega) (by omega) h₁₃
    (a.joint r hn hS rfl subset_union_left subset_union_right subset_union_left subset_union_right
      hz hj')
  omega

end FullBasin

end QGCT.Quantum.Residual.Frame
