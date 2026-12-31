module

public import QGCT.Quantum.ResidualGate

/-!
# Packing bounded local edits with dead gates

Independence requires only disjoint assigned inputs and disjoint
work regions. A dead gate in one work region cannot reappear as
a new dependency of another, because the second region would have
to include an original consumer of the dead gate.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

/-- Each replacement imports at most twelve of the current contexts
and uses at most d newly assigned coordinates. A new gate operand
must have been visible somewhere in this same batch. -/
def EditAt (D : Frame C A π) (d P : ℕ)
    (X : Finset (Fin n)) (Y Z H : Finset (Fin C.size)) (z : BitString n) (g : Fin C.size)
    (R Q : Finset (Fin n)) (f : Form (Wire n C.size)) : Prop :=
  R ⊆ A \ D.active ∧ R.card ≤ 12*P ∧ Q ⊆ X ∧ Q.card ≤ d ∧
  Ordinary f ∧ (g ∈ H → Light f) ∧
  (∀ q, Wire.gate q ∈ f.deps → q ∈ D.live ∧ q < g ∧ q ∉ Z ∧
    ∃ h ∈ Y, Wire.gate q ∈ (D.form h).deps) ∧
  ∀ x, π x → Fixed x D.z R → Fixed x z Q → f.eval (traceAt C x) = sig C g x

/-- The original local batches use at most two fresh assignments per gate. -/
abbrev Edit (D : Frame C A π) := D.EditAt 2

/-- X is the set of assigned inputs. Y is the entire region touched.
Z lists the gates that become dead. H lists the savings, including Z. -/
structure Batch (D : Frame C A π) (P : ℕ)
    (X : Finset (Fin n)) (Y Z H : Finset (Fin C.size)) (z : BitString n) : Prop where
  active : X ⊆ D.active
  charged : Y ⊆ D.mass
  dead : Z ⊆ H
  paid : H ⊆ Y
  gain : 7*X.card ≤ 2*H.card
  work : Y.card ≤ 3*H.card
  out : D.out ∉ Z
  closes : ∀ q ∈ Z, D.readers (.gate q) ⊆ Y \ Z
  edits : ∀ g ∈ Y \ Z, ∃ R Q f, D.Edit P X Y Z H z g R Q f

namespace Batch

variable {X' : Finset (Fin n)} {Y' Z' H' : Finset (Fin C.size)} {z' : BitString n}
    (a : D.Batch P X Y Z H z) (b' : D.Batch P X' Y' Z' H' z')

include a b'

lemma merge_edits (hd : Disjoint Y Y') (hx : Fixed y z X)
    (hg : g ∈ Y \ Z) :
    ∃ R Q f, D.Edit P (X ∪ X') (Y ∪ Y') (Z ∪ Z') (H ∪ H') y g R Q f := by
  obtain ⟨R,Q,f,hR,h₁,hQ,h₂,ho,hl,hp,hv⟩ := a.edits _ hg
  refine ⟨R,Q,f,hR,h₁,hQ.trans subset_union_left,h₂,ho,?_,?_,?_⟩
  · intro h
    exact hl ((mem_union.mp h).resolve_right (fun h =>
      disjoint_left.mp hd (mem_sdiff.mp hg).1 (b'.paid h)))
  · intro q hq
    obtain ⟨h₁,h₂,h₃,r,hr,h₄⟩ := hp q hq
    refine ⟨h₁,h₂,notMem_union.mpr ⟨h₃,?_⟩,r,mem_union_left _ hr,h₄⟩
    intro h
    have ht := b'.closes _ h (mem_filter.mpr ⟨D.mass_live (a.charged hr),h₄⟩)
    exact disjoint_left.mp hd hr (mem_sdiff.mp ht).1
  exact fun x px e u => hv x px e (fun i hi => (u _ hi).trans (hx i (hQ hi)))

theorem combine (hd : Disjoint Y Y') (hx : Disjoint X X') :
    ∃ v, D.Batch P (X ∪ X') (Y ∪ Y') (Z ∪ Z') (H ∪ H') v := by
  let v := fun i => if i ∈ X then z i else z' i
  have hh := hd.mono a.paid b'.paid
  have hZ := a.dead.trans a.paid
  have hZ' := b'.dead.trans b'.paid
  refine ⟨v,union_subset a.active b'.active,union_subset a.charged b'.charged,
    union_subset_union a.dead b'.dead,union_subset_union a.paid b'.paid,?_,?_,
    notMem_union.mpr ⟨a.out,b'.out⟩,?_,?_⟩
  · rw [card_union_of_disjoint hx,card_union_of_disjoint hh]
    have := a.gain
    have := b'.gain
    omega
  · rw [card_union_of_disjoint hd,card_union_of_disjoint hh]
    have := a.work
    have := b'.work
    omega
  · intro q hq g hg
    rcases mem_union.mp hq with e|e
    · obtain ⟨h,h'⟩ := mem_sdiff.mp (a.closes _ e hg)
      exact mem_sdiff.mpr ⟨mem_union_left _ h,notMem_union.mpr
        ⟨h',fun f => disjoint_left.mp hd h (hZ' f)⟩⟩
    obtain ⟨h,h'⟩ := mem_sdiff.mp (b'.closes _ e hg)
    exact mem_sdiff.mpr ⟨mem_union_right _ h,notMem_union.mpr
      ⟨fun f => disjoint_left.mp hd (hZ f) h,h'⟩⟩
  intro g h
  obtain ⟨hg,hn⟩ := mem_sdiff.mp h
  obtain ⟨hn,hn'⟩ := notMem_union.mp hn
  rcases mem_union.mp hg with e|e
  · exact a.merge_edits b' hd (fun _ h => ite_eq_left h) (mem_sdiff.mpr ⟨e,hn⟩)
  rw [union_comm X,union_comm Y,union_comm Z,union_comm H]
  exact b'.merge_edits a hd.symm
    (fun _ h => ite_eq_right (fun u => disjoint_left.mp hx u h)) (mem_sdiff.mpr ⟨e,hn'⟩)

end Batch

def sealed (D : Frame C A π) (P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) : Prop :=
  ∀ X' Y' Z' H' z', D.Batch P X' Y' Z' H' z' → Disjoint X X' → Disjoint Y Y' → H' = ∅

theorem maximal (D : Frame C A π) (P : ℕ) :
    ∃ X Y Z H z, D.Batch P X Y Z H z ∧ D.sealed P X Y := by
  let F := D.mass.powerset.filter fun H => ∃ X Y Z z, D.Batch P X Y Z H z
  have mem {X Y Z H z} (h : D.Batch P X Y Z H z) : H ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (h.paid.trans h.charged),X,Y,Z,z,h⟩
  have empty : D.Batch P ∅ ∅ ∅ ∅ D.z := by constructor <;> simp
  obtain ⟨H,hH,ht⟩ := exists_max_image F Finset.card ⟨_,mem empty⟩
  obtain ⟨X,Y,Z,z,h⟩ := (mem_filter.mp hH).2
  refine ⟨X,Y,Z,H,z,h,?_⟩
  intro X' Y' Z' H' z' h' hx hd
  obtain ⟨v,hv⟩ := h.combine h' hd hx
  have := ht _ (mem hv)
  rw [card_union_of_disjoint (hd.mono h.paid h'.paid)] at this
  exact card_eq_zero.mp (by omega)

end Frame

end QGCT.Quantum.Residual
