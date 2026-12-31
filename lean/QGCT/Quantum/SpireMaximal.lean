module

public import QGCT.Quantum.SpireReturn

/-!
# At maximum packing no three-input obstruction remains
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i j : Fin n} {z : BitString n} {g h q u v : Fin C.size}
    {p w : Wire n C.size} {b c : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {d : ℕ}
    {U V L : Finset (Fin C.size)} {r s t l : Fin C.size} {z' : BitString n} {α β : Fin n}

open scoped Classical

variable {f f' : Fin C.size → Form (Wire n C.size)} {μ μ' : Fin n → Fin C.size}
    {T' : Finset (Fin n)} {V' : Finset (Fin C.size)}

lemma selected_sub (hx : X ⊆ S) (hy : Y ⊆ U) :
    D.selected k S U ⊆ D.selected k X Y := by
  have h₁ : D.damaged Y ⊆ D.damaged U :=
    insert_subset_insert _ (union_subset_union le_rfl hy)
  have h₂ : D.danger Y ⊆ D.danger U := union_subset_union h₁ (image_mono _ h₁)
  have h₃ (d : ℕ) : D.around Y d ⊆ D.around U d := by
    induction d with
    | zero => exact h₂
    | succ d ih =>
      rw [around,around]
      exact union_subset_union ih (biUnion_subset_biUnion_of_subset_left _ ih)
  exact sdiff_subset_sdiff le_rfl (union_subset_union (union_subset_union hx le_rfl)
    (biUnion_subset_biUnion_of_subset_left _ (h₃ 5)))

lemma Regular.shrink (a : D.Regular k P X Y) (h : D.exhausted P X Y)
    (hx : X ⊆ S) (hy : Y ⊆ U) : D.Regular k P S U := by
  have ht : D.selected k S U ⊆ D.selected k X Y := selected_sub hx hy
  have he := h.mono hx hy
  have hi : D.independent k S U := fun h₁ h₂ => a.unique a.test (ht h₁) (ht h₂)
  exact ⟨⟨a.standard,a.aligned,a.bound,he.full⟩,Or.inr (he.separated hi),a.test,
    fun _ hh => a.vary _ (ht hh)⟩

structure Strong (D : Frame C A π) (k P : ℕ)
    (X : Finset (Fin n)) (Y : Finset (Fin C.size)) : Prop
    extends D.Regular k P X Y where
  open_up : ∀ {i j α g r h s t l q u b c}, ¬ D.Fork k P X Y i j α g r h s t l q u b c

theorem exhausted.packets (a : D.exhausted P X Y) (hr : D.Regular k P X Y)
    (hh : D.heavy k ⊆ Y) (hx : D.blocked k ⊆ X) :
    ∃ S T U V z F m, D.Packet k P S T U V z F m ∧
      D.Strong k P (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)) := by
  let L := D.active.powerset.filter fun S => ∃ T U V z F m, D.Packet k P S T U V z F m
  have mem {S T U V z F m} (h : D.Packet k P S T U V z F m) : S ∈ L :=
    mem_filter.mpr ⟨mem_powerset.mpr h.active,T,U,V,z,F,m,h⟩
  have empty : D.Packet k P ∅ ∅ ∅ ∅ D.z D.form (fun _ => D.out) := by
    constructor <;> simp
  obtain ⟨S,hS,hmax⟩ := exists_max_image L Finset.card ⟨_,mem empty⟩
  obtain ⟨T,U,V,z,F,m,h⟩ := (mem_filter.mp hS).2
  have ha : D.exhausted P (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)) :=
    a.mono subset_union_left subset_union_left
  refine ⟨S,T,U,V,z,F,m,h,hr.shrink a subset_union_left subset_union_left,?_⟩
  intro i j α g r w s t l q u b c p
  obtain rfl := p.same
  have he := hh.trans (show Y ⊆ Y ∪ (U ∪ V) from subset_union_left)
  obtain ⟨β,v,v',v'',w⟩ := p.opportunity ha (p.clean he (hx.trans subset_union_left))
  obtain ⟨m',F',h',hd,hg⟩ := w.offer he
  obtain ⟨z',f',μ',hv⟩ := h.combine h' (hd.mono_left subset_union_right)
    (hg.mono_left subset_union_right)
  have h₁ := hmax _ (mem hv)
  have h₂ : Disjoint S (triad i j α) :=
    hd.mono (subset_union_left.trans subset_union_right) subset_union_left
  rw [card_union_of_disjoint h₂,p.size] at h₁
  omega

lemma Packet.pressure (a : D.Packet k P S T U V z f μ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) :
    D.pressure (X ∪ (S ∪ T)) (Y ∪ (U ∪ V)) ≤ D.pressure X Y + 16*T.card := by
  have := card_union_le X (S ∪ T)
  have := card_union_le Y (U ∪ V)
  have := card_union_le S T
  have := card_union_le U V
  have := a.paired
  have := a.cost
  have := a.reserve
  unfold Frame.pressure
  omega

end QGCT.Quantum.Residual.Frame
