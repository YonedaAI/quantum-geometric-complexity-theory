module

public import QGCT.Quantum.RidgeWeighted

/-!
# Every internal site is close to an input reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {g h q u v : Fin C.size} {b : Bool} {Y : Finset (Fin C.size)} {d e : ℕ}
    {f : Form (Wire n C.size)} {U V : Finset (Fin C.size)} {t : Fin C.size}

open scoped Classical

lemma Safe.weaken (hh : D.Safe Y d g) (he : e ≤ d) : D.Safe Y e g := by
  induction d generalizing e with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero he
    exact hh
  | succ d ih =>
    rcases he.eq_or_lt with rfl|h
    · exact hh
    exact ih hh.shorter (Nat.lt_succ_iff.mp h)

lemma prior_count (hg : g ∈ V) (he : g < h) :
    (V.filter (· < g)).card < (V.filter (· < h)).card := by
  refine card_lt_card ⟨?_,fun hh => (mem_filter.mp (hh (mem_filter.mpr ⟨hg,he⟩))).2.false⟩
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans he⟩

/-- Direct users that do not themselves serve as leaves of the component. -/
def boundarySet (D : Frame C A π) (k : ℕ) (X : Finset (Fin n))
    (Y U V : Finset (Fin C.size)) := D.perimeter k X Y V \ U

lemma Five.count (a : D.Five k P X Y U V) (hg : g ∈ V) : (V.filter (· < g)).card ≤ 3 := by
  have h : V.filter (· < g) ⊂ V :=
    ⟨filter_subset _ _,fun h => (mem_filter.mp (h hg)).2.false⟩
  have := card_lt_card h
  have := a.four
  omega

namespace Bowl

variable (a : D.Bowl k P X Y U V)

include a

lemma depth (hg : g ∈ V) : (V.filter (· < g)).card ≤ 4 := by
  have h : V.filter (· < g) ⊂ V :=
    ⟨filter_subset _ _,fun h => (mem_filter.mp (h hg)).2.false⟩
  have := card_lt_card h
  have := a.maximum
  omega

lemma inputs_at (hg : g ∈ V) :
    ∃ q ∈ U ∪ V, ∃ u ∈ U ∪ V, q ≠ u ∧ g ∈ D.exits q ∧ g ∈ D.exits u := by
  have hs : (D.contacts U g ∪ D.contacts V g).card = 2 :=
    (card_union_of_disjoint (a.disjoint.mono (filter_subset _ _)
      (filter_subset _ _))).trans (a.filled _ hg)
  have h (u) (hu : u ∈ D.contacts U g ∪ D.contacts V g) :
      u ∈ U ∪ V ∧ g ∈ D.exits u := by
    have hl := (mem_sdiff.mp (a.middle hg)).1
    rcases mem_union.mp hu with h|h
    · exact ⟨mem_union_left _ (mem_filter.mp h).1,mem_filter.mpr ⟨hl,(mem_filter.mp h).2⟩⟩
    exact ⟨mem_union_right _ (mem_filter.mp h).1,mem_filter.mpr ⟨hl,(mem_filter.mp h).2⟩⟩
  obtain ⟨q,hq,u,hu,hn⟩ := one_lt_card.mp (show 1 < (D.contacts U g ∪ D.contacts V g).card by omega)
  exact ⟨q,(h _ hq).1,u,(h _ hu).1,hn,(h _ hq).2,(h _ hu).2⟩

lemma safe (hg : g ∈ V) (hc : (V.filter (· < g)).card ≤ d) (hd : d ≤ 4) :
    D.Safe Y (4-d) g := by
  induction d generalizing g with
  | zero =>
    obtain ⟨q,hq,_,_,_,he,_⟩ := a.inputs_at hg
    rcases mem_union.mp hq with h|h
    · exact (safe_front (a.direct h)).step he
    have := prior_count h (exit_lt he)
    omega
  | succ d ih =>
    obtain ⟨q,hq,_,_,_,he,_⟩ := a.inputs_at hg
    rcases mem_union.mp hq with h|h
    · exact ((safe_front (a.direct h)).step he).weaken (Nat.sub_le _ _)
    have := prior_count h (exit_lt he)
    have hq := ih h (by omega) (by omega)
    rw [show 4-d = 4-(d+1)+1 by omega] at hq
    exact hq.step he

lemma clear (hg : g ∈ V) : D.Clear Y g := (a.safe hg (a.depth hg) le_rfl).clear

lemma pair_at (hg : g ∈ V) :
    ∃ q ∈ U ∪ V, ∃ u ∈ U ∪ V, q ≠ u ∧ ∃ b, D.Pair g b (.gate q) (.gate u) := by
  obtain ⟨q,hq,u,hu,hn,e,f⟩ := a.inputs_at hg
  exact ⟨q,hq,u,hu,hn,a.two (a.clear hg).mass e f (fun t => hn (Wire.gate.inj t.symm))⟩

lemma prior (hg : g ∈ V) (he : g ∈ D.exits q) : q ∈ U ∪ V := by
  obtain ⟨u,hu,t,ht,_,_,h⟩ := a.pair_at hg
  have hh := feeds he
  rw [h.deps] at hh
  simp only [mem_insert,mem_singleton,Wire.gate.injEq] at hh
  rcases hh with rfl|rfl <;> assumption

lemma closes (hg : g ∈ V) : D.exits g ⊆ D.boundarySet k X Y U V ∪ (U ∪ V) := by
  intro u hu
  by_cases he : u ∈ U
  · exact mem_union_right _ (mem_union_left _ he)
  by_cases hd : u ∈ D.frontline k X Y
  · exact mem_union_left _ (mem_sdiff.mpr
      ⟨mem_inter.mpr ⟨hd,mem_biUnion.mpr ⟨g,hg,hu⟩⟩,he⟩)
  exact mem_union_right _ (mem_union_right _
    (a.closed _ hg _ hu (mem_sdiff.mpr ⟨live_exit hu,hd⟩)))

lemma terminal (hv : v ∈ V) (hm : ∀ g ∈ V, g ≤ v) :
    D.exits v ⊆ D.boundarySet k X Y U V := by
  intro g hg
  apply (mem_union.mp (a.closes hv hg)).resolve_right
  intro h
  rcases mem_union.mp h with h|h
  · exact (a.early hm h).not_ge (exit_lt hg).le
  exact (exit_lt hg).not_ge (hm _ h)

lemma lower : 2 ≤ (D.boundarySet k X Y U V).card := by
  obtain ⟨v,hv,hm⟩ := exists_max_image V id (card_pos.mp (by have := a.minimum;omega))
  exact (a.terminal_size (a.clear hv)
    ((a.terminal hv hm).trans (sdiff_subset.trans inter_subset_left))).trans
      (card_le_card (a.terminal hv hm))

end Bowl

end QGCT.Quantum.Residual.Frame
