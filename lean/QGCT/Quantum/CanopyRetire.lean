module

public import QGCT.Quantum.ResidualTerminal

/-!
# Larger assignments with local batch certificates
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {ρ n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}

/-- Retire labels and set their preferred values without performing
any gate edits. The equations and the live readers stay unchanged. -/
def retire (D : Frame C A π) (X : Finset (Fin n)) (z : BitString n) :
    Frame C A π :=
  let S := X ∩ D.active
  let v : BitString n := fun i => if i ∈ S then z i else D.z i
  have h (g : Fin C.size) (x : BitString n) (hx : Fixed x v (D.context g)) :
      Fixed x D.z (D.context g) :=
    fun i hi => (hx i hi).trans (ite_eq_right (fun hu =>
      disjoint_left.mp (D.free g) hi (mem_inter.mp hu).2))
  { D with
    active := D.active \ X
    sub := sdiff_subset.trans D.sub
    z := v
    free := fun g => (D.free g).mono_right sdiff_subset
    explain := fun g hg x hx he => D.explain g hg x hx (h _ _ he)
    inactive := fun g hg x y hx hy hv he => D.inactive g hg x y hx hy
      (fun i hi => hv i (fun hu => hi (mem_sdiff.mp hu).1)) (h _ _ he) }

lemma retire_old (D : Frame C A π) (X : Finset (Fin n)) (z : BitString n)
    (hi : i ∉ D.active) : (D.retire X z).z i = D.z i :=
  ite_eq_right (fun hu => hi (mem_inter.mp hu).2)

lemma retire_new (D : Frame C A π) (hx : X ⊆ D.active) (z : BitString n)
    (hi : i ∈ X) : (D.retire X z).z i = z i :=
  ite_eq_left (mem_inter.mpr ⟨hi,hx hi⟩)

/-- After retiring the chosen labels, save operations by an ordinary
batch with no further assignments. Price each retired label at 3 + 1/ρ. -/
structure Census (D : Frame C A π) (P ρ : ℕ)
    (X : Finset (Fin n)) (Y Z H : Finset (Fin C.size)) (z : BitString n) : Prop where
  active : X ⊆ D.active
  gain : (3*ρ+1)*X.card ≤ ρ*H.card
  batch : (D.retire X z).Batch (2*P+1) ∅ Y Z H z

namespace Census

variable (a : D.Census P ρ X Y Z H z)

include a

lemma lift (hs : X ⊆ S) (hy : Fixed y z X) :
    (D.retire S y).Batch (2*P+1) ∅ Y Z H z := by
  let h := a.batch
  refine ⟨empty_subset _,h.charged,h.dead,h.paid,h.gain,h.work,h.out,h.closes,?_⟩
  intro g hg
  obtain ⟨R,Q,f,hr,hc,hq,ht,ho,hl,hp,hf⟩ := h.edits _ hg
  refine ⟨R,Q,f,?_,hc,hq,ht,ho,hl,hp,?_⟩
  · intro i hi
    obtain ⟨ha,hn⟩ := mem_sdiff.mp (hr hi)
    refine mem_sdiff.mpr ⟨ha,fun h => hn ?_⟩
    obtain ⟨ht,he⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨ht,fun f => he (hs f)⟩
  intro x px hx
  apply hf x px
  intro i hi
  refine (hx _ hi).trans ?_
  by_cases hn : i ∈ D.active
  · have hi' : i ∈ X := by
      by_contra he
      exact (mem_sdiff.mp (hr hi)).2 (mem_sdiff.mpr ⟨hn,he⟩)
    change (if i ∈ S ∩ D.active then y i else D.z i) = _
    rw [ite_eq_left (mem_inter.mpr ⟨hs hi',hn⟩),hy _ hi',D.retire_new a.active _ hi']
  rw [retire_old _ _ _ hn,retire_old _ _ _ hn]

theorem combine (b' : D.Census P ρ X' U V L y) (hx : Disjoint X X') (hy : Disjoint Y U) :
    ∃ v, D.Census P ρ (X ∪ X') (Y ∪ U) (Z ∪ V) (H ∪ L) v := by
  let v : BitString n := fun i => if i ∈ X then z i else y i
  have ht := a.lift (S:=X ∪ X') (y:=v) subset_union_left (fun _ h => ite_eq_left h)
  have hs := b'.lift (S:=X ∪ X') (y:=v) subset_union_right
    (fun _ h => ite_eq_right (fun f => disjoint_left.mp hx f h))
  obtain ⟨u,hu⟩ := ht.combine hs hy (disjoint_empty_left _)
  rw [empty_union] at hu
  refine ⟨v,union_subset a.active b'.active,?_,?_⟩
  · rw [card_union_of_disjoint hx,card_union_of_disjoint (hy.mono a.batch.paid b'.batch.paid)]
    rw [mul_add,mul_add]
    exact Nat.add_le_add a.gain b'.gain
  refine ⟨hu.active,hu.charged,hu.dead,hu.paid,hu.gain,hu.work,hu.out,hu.closes,?_⟩
  intro g hg
  obtain ⟨R,Q,f,hr,hc,hq,hk,ho,hl,hp,hf⟩ := hu.edits _ hg
  exact ⟨R,Q,f,hr,hc,hq,hk,ho,hl,hp,fun x px h _ => hf x px h
    (fun _ hh => (notMem_empty _ (hq hh)).elim)⟩

end Census

end Frame
end QGCT.Quantum.Residual
