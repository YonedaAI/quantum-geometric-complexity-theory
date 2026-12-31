module

public import QGCT.Cycles.Assignment

/-!
# Restricting a switching network to a subset of tracks
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

variable {U : X → Prop} {g : Stage α X} {D : Network α X}

def representative (g : Stage α X) (U : X → Prop) (k : X)
    (h : ∃ z : Subtype U, g.key z.val=k) := h.choose

def project (U : X → Prop) (g : Stage α X) : Stage α (Subtype U) where
  key x := representative g U (g.key x.val) ⟨x,rfl⟩
  bit a x := g.bit a x.val

theorem project_key (x y : Subtype U) :
    (project U g).key x=(project U g).key y ↔ g.key x.val=g.key y.val := by
  have ht (z : Subtype U) : g.key ((project U g).key z).val=g.key z.val :=
    (show ∃ a : Subtype U, g.key a.val=g.key z.val from ⟨z,rfl⟩).choose_spec
  constructor
  · intro h
    rw [← ht x,h,ht]
  intro h
  change representative g U (g.key x.val) _=representative g U (g.key y.val) _
  congr 1

theorem project_tag (x y : Subtype U) :
    (project U g).tag S x=(project U g).tag S y ↔ g.tag S x.val=g.tag S y.val := by
  rw [Stage.tag,Stage.tag,Prod.mk.injEq,project_key,Stage.tag,Stage.tag,Prod.mk.injEq]
  rfl

def Respects (S : Set α) (D : Network α X) (U : X → Prop) :=
  ∀ g∈D, ∀ x y, g.tag S x=g.tag S y → (U x ↔ U y)

theorem Flow.projected {a b : Equiv.Perm X} (h : Flow S D a b)
    (hr : Respects S D U) (ha : ∀ x, U (a x) ↔ U x) :
    ∃ hb, Flow S (D.map (project U)) (a.subtypePerm ha) (b.subtypePerm (p:=U) hb) := by
  induction D generalizing a with
  | nil =>
    rw [Flow] at h
    subst b
    exact ⟨ha,rfl⟩
  | cons g D ih =>
    obtain ⟨c,he,hc⟩ := h
    have hc' (x) : U (c x) ↔ U x := (hr g List.mem_cons_self _ _ (he x)).symm.trans (ha x)
    obtain ⟨hb,hb'⟩ := ih hc (fun f hf => hr f (List.mem_cons_of_mem _ hf)) hc'
    exact ⟨hb,c.subtypePerm hc',fun x => (project_tag _ _).mpr (he x.val),hb'⟩

theorem Carries.projected {a b : Y → Subtype U} {H : Y → Prop}
    (h : Carries S D H (Subtype.val ∘ a) (Subtype.val ∘ b))
    (hr : Respects S D U) : Carries S (D.map (project U)) H a b := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨hv',hp⟩ := hv.projected hr (fun _ => Iff.rfl)
  rw [Equiv.Perm.subtypePerm_one] at hp
  exact ⟨_,hp,fun i hi => Subtype.ext (he i hi)⟩

end Switching

end QGCT.Cycles
