module

public import QGCT.Quantum.ContourSuffix

/-!
# Recovering both readers of every exterior pair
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

lemma screenPins_subset {W : Finset (Fin C.size)}
    (hs : S ⊆ T) (hu : U ⊆ V) (hh : H ⊆ W) :
    D.screenPins S U H ⊆ D.screenPins T V W :=
  union_subset_union (union_subset_union (biUnion_subset_biUnion_of_subset_left _ hs)
    (biUnion_subset_biUnion_of_subset_left _ hu)) (biUnion_subset_biUnion_of_subset_left _ hh)

namespace FullBasin

variable (a : D.FullBasin k P X Y T U V F) (r : D.Readers k X Y)
include a

/-- Only the later boundary readers whose twins precede v are held fixed
in this test. Other assigned labels may be varied counterfactually. -/
lemma detect (hi : i ∈ D.exteriorPairs k X Y T V) (p : D.OutsidePair i U V F g h v b)
    (hT : T ⊆ E) (hE : F.image r.tag ⊆ E)
    (hu : (U ∪ V) ∪ F ⊆ H) (hh : h ∈ H)
    (hs : ∀ t ∈ r.later F, x (r.tag t) = r.bit t)
    (hx : Fixed x D.z (D.screenPins E (U ∪ V) H))
    (hp : ∀ y, Varies x y E → π y ∧ sig C D.out y = y i) :
    sig C v x = b := by
  obtain ⟨d,he⟩ := a.cut r hi p
  have hd : d.labels ⊆ E := by
    rw [ControlledCut.labels,he]
    exact insert_subset (hT (exterior_sub hi)) ((image_mono _ r.open_sub).trans hE)
  have ho : Fixed x D.z d.pins := fun _ h => hx _ (screenPins_subset hd
    (filter_subset _ _) ((union_subset_union (filter_subset _ _) r.open_sub).trans hu) h)
  have hfix (y) (hy : Varies x y d.labels) (q) (hq : q ∈ r.fixedSites V F v h)
      (hne : q ≠ h) : sig C q y = sig C q x := by
    have hl := (r.earlier hq hne).1
    have hf := (mem_filter.mp hl).1
    have hctx := screenPins_gate hx (hu (mem_union_right _ hf))
    have hvar : Varies x y D.active := fun _ ne => hy _ (fun e => ne (d.sub e))
    have ha := r.reads _ (a.fresh hf)
    have h₁ := ha.equation (hp x (fun _ _ => rfl)).1 hctx
    have h₂ := ha.equation (hp y (fun _ ne => hy _ (fun e => ne (hd e)))).1
      (D.fixed_other hvar hctx)
    have hn : r.tag q ∉ d.labels := by
      rw [ControlledCut.labels,he]
      exact r.blocked a hi hq hne
    have eq : traceAt C x (.input (r.tag q)) = r.bit q := hs _ hl
    have eq' : traceAt C y (.input (r.tag q)) = r.bit q := (hy _ hn).symm.trans eq
    rw [h₁,h₂,eq,eq',merge_forces,merge_forces]
  have after (q) (hq : q ∈ r.openSites V F v) :
      ∀ u ∈ D.readers (.input (d.label q)), u ∉ (U ∪ V).filter (v < ·) → v < u := by
    rw [he]
    exact fun _ h _ => (mem_filter.mp hq).2 _ h
  have ht := d.reveal p.right (fun h => (mem_filter.mp h).2.false)
    (fun _ h => r.after h (exit_lt p.right.right)) hfix after ho (screenPins_gate hx hh)
    (fun _ h => hp _ (fun _ ne => h _ (fun e => ne (hd e))))
  simpa using ht.1

/-- The same payment remains valid at the original word. Marker order
is needed only to transport the value of the common predecessor. -/
lemma restore (hi : i ∈ D.exteriorPairs k X Y T V) (p : D.OutsidePair i U V F g h v b)
    (hT : T ⊆ E) (hE : F.image r.tag ⊆ E)
    (hu : (U ∪ V) ∪ F ⊆ H) (hh : h ∈ H)
    (hz : ∀ t ∈ r.later F, z (r.tag t) = r.bit t)
    (hl : D.marker i ≤ D.marker j)
    (hx : D.LabTest j E ((r.later F).image r.tag) (D.screenPins E (U ∪ V) H) z x) :
    sig C v x = b := by
  obtain ⟨y,_,hy,hxy,hv,hp⟩ := hx.1.2 i (hT (exterior_sub hi))
  have hm := a.earliest (a.targets (exterior_sub hi))
  rw [p.readers] at hm
  have ho : v < D.marker i := by
    rcases mem_insert.mp hm with he|he
    · rw [he];exact exit_lt p.left.right
    rw [mem_singleton.mp he]
    exact exit_lt p.right.right
  rw [hv _ (D.prior _ _ (feeds p.right.right)).1 (ho.trans_le hl)]
  refine a.detect r hi p hT hE hu hh ?_ (screenPins_move hx.2.1 le_rfl hxy) hp
  intro t ht
  exact (hy _ (hE (mem_image_of_mem _ (mem_filter.mp ht).1))).trans
    ((hx.2.2 _ (mem_image_of_mem _ ht)).trans (hz _ ht))

end FullBasin

end QGCT.Quantum.Residual.Frame
