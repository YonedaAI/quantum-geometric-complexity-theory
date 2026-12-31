module

public import QGCT.Cycles.Aligned

/-!
# Compressing to twice the full correction rank

Rows already aligned at full visibility can be discarded simultaneously
for every marking and field. The remaining rows are few by the two
opposite label orders.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Trim

variable {I J L K : Type*}

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable [Fintype I] [DecidableEq I] [Field K] {r : ℕ}

universe u

variable {P : BinaryPool α I J} {F : Finset I}

theorem trim (h : ∀ i∈F, Aligned P i) :
    ∃ n, ∃ Q : BinaryPool α (Fin n) J, n+#F=Fintype.card I ∧
      ∀ (K : Type u) [Field K] (S : Set α) (r : ℕ),
        Affordable K P S r ↔ Affordable K Q S r := by
  generalize hd : #F=d
  induction d generalizing I with
  | zero =>
    let e := (Fintype.equivFin I).symm
    refine ⟨_,P.reindex e,by simp,fun K _ S r => ?_⟩
    simp only [Affordable,Contract.reindex_iff]
  | succ d ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0<#F)
    let F' := Finset.subtype (·≠i) F
    have hf : #F'=d := by
      rw [show F'=Finset.subtype (·≠i) F from rfl,card_subtype,filter_ne',card_erase_of_mem hi]
      omega
    have hh : ∀ z∈F', Aligned (omitRow P i) z := fun z hz =>
      h z.val (mem_subtype.mp hz)
    obtain ⟨n,Q,hn,hq⟩ := ih hh hf
    have hc : 0<Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    have hs : Fintype.card {z // z≠i}=Fintype.card I-1 := by simp
    exact ⟨n,Q,by omega,fun K _ S r => (omit_iff (h i hi)).symm.trans (hq K S r)⟩

omit [DecidableEq I] in
theorem test_mem {p : I → Prop} {d : DecidablePred p} {i : I} (h : p i) :
    i∈@Finset.filter I p d univ := by
  let _ := d
  exact mem_filter.mpr ⟨mem_univ _,h⟩

theorem mismatch_bound (h : r∈ranks K P Set.univ) :
    #{i | ¬ Aligned P i} ≤ 2*r := by
  obtain ⟨e,he⟩ := Marking.aligned h
  obtain ⟨A,ha,rfl⟩ := h
  let f : I → Set.range (P.source Set.univ) := fun i => ⟨P.source Set.univ i,i,rfl⟩
  have hs : LabelSupport f (f ∘ e) A.val := fun y x hx =>
    Subtype.ext ((ha _ _ hx).trans (he y).symm)
  have hh := hs.distance (Equiv.refl I)
  have hb : basisMap K (Equiv.refl I)=1 := by ext;simp [Matrix.one_apply]
  rw [hb] at hh
  apply le_trans _ hh
  apply card_le_card
  intro i hi
  refine test_mem (fun h' => (mem_filter.mp hi).2 ?_)
  exact (congrArg Subtype.val (show f i=f (e i) from h')).trans (he i)

theorem discard (h : r∈ranks K P Set.univ) :
    ∃ n, ∃ Q : BinaryPool α (Fin n) J, n≤2*r ∧
      ∀ (L : Type u) [Field L] (S : Set α) (s : ℕ),
        IsLeast (ranks L P S) s ↔ IsLeast (ranks L Q S) s := by
  let F := univ.filter (Aligned P)
  obtain ⟨n,Q,hn,hq⟩ := trim.{u} (P:=P) (F:=F) (fun _ h' => (mem_filter.mp h').2)
  have hm := mismatch_bound h
  have he : #F + #{i | ¬ Aligned P i}=Fintype.card I := by
    rw [show F=univ.filter (Aligned P) from rfl,card_filter_add_card_filter_not,card_univ]
  exact ⟨n,Q,by omega,fun L _ S s => ⟨minimum_of_affordable (hq L S),
    minimum_of_affordable (fun a => (hq L S a).symm)⟩⟩

end Trim

end Switching

end QGCT.Cycles
