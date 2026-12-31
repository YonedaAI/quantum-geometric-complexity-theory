module

public import QGCT.Cycles.Essential

/-!
# Lower bounds from a minimal accepting set

The baseline must be positive as soon as removing any one of at least
two marks restores the baseline. With zero baseline, the first strict
increase would already occur at a single mark.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Matrix Finset QGCT.GeometricComplexity
open scoped Classical

namespace QGCT.Cycles

namespace Switching

variable {α X Y : Type*} {S : Set α} {p k : ℕ}

namespace Marking

variable {I J L K : Type*}

open QGCT.Masking.Coherent.Quotients.Fusion.Parallel.Fiber (LabelSupport)

variable {P : BinaryPool α I J} {T : Set α} {r : ℕ}

variable [Fintype I] [DecidableEq I] [Field K] {F : Finset α} {b : ℕ}

def Realizes (K : Type*) [Field K] (P : BinaryPool α I J) (b : ℕ) (M : Set α → Prop) :=
  ∀ S, IsLeast (ranks K P S) (b + if M S then 1 else 0)

theorem rank_zero_iff : 0∈ranks K P S ↔ ∀ i, P.source S i=P.target S i := by
  constructor
  · rintro ⟨A,ha,hr⟩ i
    rw [← Matrix.finrank_range_mulVecLin,Submodule.finrank_eq_zero,
      LinearMap.range_eq_bot] at hr
    have he : A.val=1 := sub_eq_zero.mp (Matrix.mulVecLin_injective
      (hr.trans Matrix.mulVecLin_zero.symm))
    exact ha i i (by rw [he];simp)
  intro h
  refine ⟨1,?_,by simp⟩
  intro i j hn
  have he : i=j := by
    by_contra he
    exact hn (by simp [he])
  rw [he,h]

theorem zero_glue (hf : 1<#F) (hz : ∀ a∈F, 0∈ranks K P ((F:Set α)\{a})) :
    0∈ranks K P (F:Set α) := by
  apply rank_zero_iff.mpr
  intro i
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<#F)
  have he : P.F i=P.G i := congrArg Prod.fst (rank_zero_iff.mp (hz a ha) i)
  refine Prod.ext he (funext fun c => ?_)
  obtain ⟨d,hd,hne⟩ := exists_mem_ne hf c
  have h := congrFun (congrArg Prod.snd (rank_zero_iff.mp (hz d hd) i)) c
  simpa [BinaryPool.source,BinaryPool.target,hne.symm] using h

theorem two_classes (h : r∈ranks K P S) (hn : 0∉ranks K P S) :
    2≤classes P S := by
  obtain ⟨e,he⟩ := aligned h
  rw [classes,Nat.card_eq_fintype_card]
  by_contra! hh
  have hs := Fintype.card_le_one_iff.mp (by omega :
    Fintype.card (Set.range (P.source S))≤1)
  apply hn
  apply rank_zero_iff.mpr
  intro i
  exact (congrArg Subtype.val (hs ⟨_,i,rfl⟩ ⟨_,e i,rfl⟩)).trans (he i)

variable {M : Set α → Prop}

theorem Realizes.reject (h : Realizes K P b M) (hs : ¬M S) :
    IsLeast (ranks K P S) b := by simpa [hs] using h S

theorem Realizes.accept (h : Realizes K P b M) (hs : M S) :
    IsLeast (ranks K P S) (b+1) := by simpa [hs] using h S

theorem Realizes.critical (h : Realizes K P b M) (hw : M F)
    (hl : ∀ a∈F, ¬ M ((F:Set α)\{a})) : Critical P F := by
  apply critical_of_loss (h.accept hw).1
  exact fun a ha => ⟨b,(h.reject (hl a ha)).1,fun hh =>
    (Nat.not_succ_le_self b) ((h.accept hw).2 hh)⟩

theorem Realizes.baseline_pos (h : Realizes K P b M) (hw : M F)
    (hl : ∀ a∈F, ¬ M ((F:Set α)\{a})) (hf : 1<#F) : 0<b := by
  by_contra! hn
  have hb : b=0 := by omega
  subst b
  have hz := zero_glue hf (P:=P) (K:=K) (fun a ha => (h.reject (hl a ha)).1)
  exact Nat.not_succ_le_self _ ((h.accept hw).2 hz)

theorem Realizes.row_lower (h : Realizes K P b M) (h₀ : ¬ M ∅) (hw : M F)
    (hl : ∀ a∈F, ¬ M ((F:Set α)\{a})) (hf : 1<#F) :
    2+#F ≤ Fintype.card I := by
  have hp := h.baseline_pos hw hl hf
  have hc := two_classes (h.reject h₀).1 (fun hz => (not_le.mpr hp) ((h.reject h₀).2 hz))
  exact (Nat.add_le_add_right hc _).trans (h.critical hw hl).rows

end Marking

end Switching

end QGCT.Cycles
