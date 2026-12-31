module

public import QGCT.Cycles.Delete

/-!
# Simultaneous deletion of any acyclic family of forced transitions

The entire set of attainable ordinary ranks shifts down by the number of
deleted rows. The compressed pool is fixed across subsets and fields.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Contract

variable {I J L K : Type*}

universe u

variable [Fintype I] [DecidableEq I] {P : BinaryPool α I J} {F : Finset I}

def Removable (P : BinaryPool α I J) (F : Finset I) (w : I → ℕ) :=
  ∀ x∈F, ∃ y, w y < w x ∧ Locked P x y

theorem prune (w : I → ℕ) (h : Removable P F w) :
    ∃ n, ∃ Q : BinaryPool α (Fin n) J, n+#F=Fintype.card I ∧
      ∀ (K : Type u) [Field K] (S : Set α) (r : ℕ),
        r∈ranks K P S ↔ ∃ s∈ranks K Q S, r=s+#F := by
  generalize hd : #F=d
  induction d generalizing I with
  | zero =>
    let e := (Fintype.equivFin I).symm
    refine ⟨_,P.reindex e,by simp,fun K _ S r => ?_⟩
    simp only [reindex_iff,add_zero,exists_eq_right']
  | succ d ih =>
    have hne : F.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,hx,hmax⟩ := F.exists_max_image w hne
    obtain ⟨y,hy,hxy⟩ := h x hx
    let t : {i // i≠x} := ⟨y,fun e => (lt_irrefl _) (by rwa [e] at hy)⟩
    let F' := Finset.subtype (·≠x) F
    have hf : #F'=d := by
      rw [show F'=Finset.subtype (·≠x) F from rfl,card_subtype,filter_ne',card_erase_of_mem hx]
      omega
    have hh : Removable (delete P x t) F' (w ∘ Subtype.val) := by
      intro z hz
      have hz' : z.val∈F := mem_subtype.mp hz
      obtain ⟨a,ha,hl⟩ := h z.val hz'
      have hne' : a≠x := fun he => (not_lt.mpr (hmax z.val hz')) (he ▸ ha)
      exact ⟨⟨a,hne'⟩,ha,keep_locked t hxy z.property hne' hl⟩
    obtain ⟨n,Q,hn,hq⟩ := ih _ hh hf
    have hc : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨x⟩
    have hs : Fintype.card {i // i≠x}=Fintype.card I-1 := by simp
    refine ⟨n,Q,by omega,fun K _ S r => ?_⟩
    rw [delete_iff t hxy]
    constructor
    · rintro ⟨a,ha,rfl⟩
      obtain ⟨s,hb,hs⟩ := (hq K S a).mp ha
      exact ⟨s,hb,by omega⟩
    rintro ⟨s,hb,rfl⟩
    exact ⟨s+d,(hq _ _ _).mpr ⟨s,hb,rfl⟩,by omega⟩

end Contract

end Switching

end QGCT.Cycles
