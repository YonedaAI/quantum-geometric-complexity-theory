module

public import QGCT.Quantum.BranchStage

/-!
# Retiring a small region behind a fixed boundary
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x z : BitString n} {g h q v : Fin C.size} {p : Wire n C.size}
    {b c : Bool} {Y H : Finset (Fin C.size)} {S T : Finset (Fin n)} {d e : ℕ}
    {f : Form (Wire n C.size)} {W : Finset (Fin C.size)}

open scoped Classical

/-- Edits with the entire restriction as their local input budget. -/
def Facile (D : Frame C A π) (P : ℕ) (T : Finset (Fin n)) (z : BitString n)
    (W : Finset (Fin C.size)) (g : Fin C.size) :=
  ∃ f : Form (Wire n C.size), Light f ∧ f.deps ⊆ (D.form g).deps ∧
    (∀ q ∈ W, Wire.gate q ∉ f.deps) ∧
    ∃ R ⊆ A \ D.active, R.card ≤ 12*P ∧
      ∀ x, π x → Fixed x D.z R → Fixed x z T → f.eval (traceAt C x) = sig C g x

lemma Saved.facile (h : D.Saved P S b g) (hs : S ⊆ T)
    (hz : ∀ i ∈ S, z i = b) (ht : ∀ q ∈ W, g ∉ D.exits q)
    (hg : g ∈ D.live) : D.Facile P T z W g := by
  obtain ⟨f,hf,hsub,R,hR,hr,hv⟩ := h
  refine ⟨f,hf,hsub,fun q hq he => ht q hq (mem_filter.mpr ⟨hg,hsub he⟩),R,hR,hr,?_⟩
  exact fun x px hx he => hv _ px hx (fun i hi => (he _ (hs hi)).trans (hz _ hi))

lemma FixedAt.facile (h : D.FixedAt P S b d (.gate g) c) (hd : d ≤ 12)
    (hs : S ⊆ T) (hz : ∀ i ∈ S, z i = b) : D.Facile P T z W g := by
  obtain ⟨R,hR,hr,hv⟩ := h
  exact ⟨_,Light.fixed c,empty_subset _,by simp [Form.deps,Atom.deps],R,hR,
    hr.trans (Nat.mul_le_mul_right _ hd),fun x px hx he =>
      (hv _ px hx (fun i hi => (he _ (hs hi)).trans (hz _ hi))).symm⟩

lemma layered_card (hc : W.card ≤ 4) (he : ∀ g ∈ W, D.exits g ⊆ H ∪ W) :
    D.Layers 4 H W := by
  refine ⟨fun g => (W.filter (· < g)).card,?_⟩
  intro g hg
  have h₁ : W.filter (· < g) ⊂ W :=
    ⟨filter_subset _ _,fun h => (mem_filter.mp (h hg)).2.false⟩
  refine ⟨(card_lt_card h₁).trans_le hc,?_⟩
  intro p hp
  rcases mem_union.mp (he _ hg hp) with h|h
  · exact Or.inl h
  refine Or.inr ⟨h,card_lt_card ⟨?_,?_⟩⟩
  · intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,(mem_filter.mp hv).2.trans (exit_lt hp)⟩
  intro h
  exact (mem_filter.mp (h (mem_filter.mpr ⟨hg,exit_lt hp⟩))).2.false

lemma Layers.enlarge (a : D.Layers d H W) (h : d ≤ e) : D.Layers e H W := by
  obtain ⟨f,hf⟩ := a
  exact ⟨f,fun _ hg => ⟨(hf _ hg).1.trans_le h,(hf _ hg).2⟩⟩

theorem exhausted.priced_large (a : D.exhausted P X Y)
    (ht : T ⊆ D.active) (hx : Disjoint X T) (hc : T.card ≤ 6)
    (hh : ∀ g ∈ H, (g ∈ D.mass ∧ g ∉ Y) ∧ D.Facile P T z W g)
    (hw : ∀ g ∈ W, D.Clear Y g) (hd : Disjoint H W) (hl : D.Layers 9 H W)
    (hne : T.Nonempty) : H.card + W.card < 4*T.card := by
  by_contra! h
  have hp : D.Plan P T H ∅ H W z := by
    refine ⟨ht,fun g hg => (hh g hg).1.1,fun g hg => (hw g hg).mass,hd,empty_subset _,
      le_rfl,h,by omega,?_,by simp,hl,?_⟩
    · exact notMem_union.mpr ⟨notMem_empty _,fun e => (hw _ e).out rfl⟩
    intro g hg
    have hu := (mem_sdiff.mp hg).1
    obtain ⟨f,hf,hsub,hq,R,hR,hr,hv⟩ := (hh g hu).2
    refine ⟨R,T,f,hR,hr,le_rfl,hc,hf.ordinary,fun _ => hf,?_,hv⟩
    intro q he
    have hh := D.prior _ _ (hsub he)
    exact ⟨hh.1,hh.2,notMem_union.mpr ⟨notMem_empty _,fun e => hq _ e he⟩,g,hu,hsub he⟩
  have hz := a _ _ _ _ _ _ hp hx (disjoint_union_right.mpr
    ⟨disjoint_right.mpr fun _ h => (hh _ h).1.2,disjoint_right.mpr fun _ h => (hw _ h).free⟩)
  have := card_pos.mpr hne
  have := congrArg Finset.card hz
  rw [card_union_of_disjoint hd,card_empty] at this
  omega

theorem exhausted.priced (a : D.exhausted P X Y)
    (ht : T ⊆ D.active) (hx : Disjoint X T) (hc : T.card ≤ 4)
    (hh : ∀ g ∈ H, (g ∈ D.mass ∧ g ∉ Y) ∧ D.Facile P T z W g)
    (hw : ∀ g ∈ W, D.Clear Y g) (hd : Disjoint H W) (hl : D.Layers 4 H W)
    (hne : T.Nonempty) : H.card + W.card < 4*T.card := by
  exact a.priced_large ht hx (hc.trans (by decide)) hh hw hd (hl.enlarge (by decide)) hne

lemma exhausted.four (a : D.exhausted P X Y) (ha : T ⊆ D.active)
    (hx : Disjoint X T) (hc : T.card = 4) (b : Bool) : (D.paid P Y T b).card ≤ 15 := by
  let H := D.paid P Y T b
  have h : H.card + (∅ : Finset (Fin C.size)).card < 4*T.card := by
    apply a.priced (z:=fun _ => b) ha hx hc.le _ (by simp) (disjoint_empty_right _)
      (layers_empty D _ _) (card_pos.mp (by omega))
    intro g hg
    have hm := (mem_filter.mp hg).1
    have hn := (mem_filter.mp hg).2
    exact ⟨⟨hm,hn.1⟩,hn.2.facile le_rfl (fun _ _ => rfl) (by simp) (D.mass_live hm)⟩
  change H.card ≤ 15
  omega

end QGCT.Quantum.Residual.Frame
