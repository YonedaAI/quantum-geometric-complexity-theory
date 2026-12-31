module

public import QGCT.Cycles.Trim

/-!
# Pivotal marks force both row and price lower bounds

Each mark may have its own larger witnessing input. Every such input
must contain the common set D. No unique least accepting set or global
choice of a cheapest transport is required.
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

variable [Fintype I] [DecidableEq I] [Field K] {b : ℕ} {M : Set α → Prop}
    {D : Finset α}

def Pivotal (M : Set α → Prop) (D : Finset α) :=
  ∀ a∈D, ∃ T, (D:Set α)⊆T ∧ M T ∧ ¬ M (T\{a})

theorem zero_join (hs : 0∈ranks K P S) (ht : 0∈ranks K P T) :
    0∈ranks K P (S∪T) := by
  apply rank_zero_iff.mpr
  intro i
  have he := rank_zero_iff.mp hs i
  have hf := rank_zero_iff.mp ht i
  simp only [BinaryPool.source,BinaryPool.target,Prod.mk.injEq,funext_iff] at he hf ⊢
  refine ⟨he.1,fun a => ?_⟩
  by_cases ha : a∈S
  · simpa [ha] using he.2 a
  simpa [ha] using hf.2 a

theorem Realizes.pivotal_pos (h : Realizes K P b M) (hd : Pivotal M D) (hf : 1<#D) :
    0<b := by
  by_contra! hn
  have hb : b=0 := by omega
  subst b
  obtain ⟨a,ha,c,hc,hn⟩ := one_lt_card.mp hf
  obtain ⟨T,ht,hT,hT'⟩ := hd a ha
  obtain ⟨U,hu,_,hU'⟩ := hd c hc
  have hz := zero_join (h.reject hT').1 (h.reject hU').1
  have hh : 0∈ranks K P T := by
    apply rank_zero_iff.mpr
    intro i
    apply target_mono _ (rank_zero_iff.mp hz i)
    intro x hx
    by_cases he : x=a
    · subst x
      exact .inr ⟨hu ha,hn⟩
    exact .inl ⟨hx,he⟩
  exact Nat.not_succ_le_self _ ((h.accept hT).2 hh)

theorem Realizes.pivotal_critical (h : Realizes K P b M) (hd : Pivotal M D) :
    Critical P D := by
  intro a ha
  obtain ⟨T,ht,hT,hT'⟩ := hd a ha
  obtain ⟨e,he⟩ := aligned (h.accept hT).1
  obtain ⟨A,hA,hr⟩ := (h.reject hT').1
  by_contra! hn
  apply Nat.not_succ_le_self b
  apply (h.accept hT).2
  refine ⟨A,fun y x hx => ?_,hr⟩
  have hxy : P.source (T\{a}) x=P.source (T\{a}) (e y) :=
    (hA y x hx).trans (target_mono Set.sdiff_subset (he y)).symm
  obtain ⟨hf,hb⟩ := source_iff.mp hxy
  refine Eq.trans ?_ (he y)
  apply source_iff.mpr
  refine ⟨hf,fun c hc => ?_⟩
  by_cases he' : c=a
  · subst c
    exact hn x (e y) (source_mono (T:=T\{a}) (S:=(D:Set α)\{a})
      (fun _ hx => ⟨ht hx.1,hx.2⟩) hxy)
  exact hb c ⟨hc,he'⟩

theorem Realizes.pivotal_rows (h : Realizes K P b M) (hd : Pivotal M D)
    (hf : 1<#D) : 2+#D≤Fintype.card I := by
  have hb := h.pivotal_pos hd hf
  have h₀ := h ∅
  have hn : 0∉ranks K P ∅ := by
    intro he
    have hz := h₀.2 he
    omega
  have ht := two_classes h₀.1 hn
  exact (Nat.add_le_add_right ht _).trans (h.pivotal_critical hd).rows

universe u
variable {K₀ : Type u} [Field K₀]

theorem Realizes.compress (h : Realizes K₀ P b M) :
    ∃ n≤2*(b+1), ∃ E : Form α (Fin n), Realizes K₀ E.pool b M := by
  obtain ⟨n,Q,hn,hq⟩ := Trim.discard.{u} (h Set.univ).1
  have hh : Realizes K₀ Q b M := fun S => (hq K₀ S _).mp (h S)
  obtain ⟨E,he⟩ := normalized (hh Set.univ).1
  refine ⟨n,by split at hn <;> omega,E,fun S => ?_⟩
  rw [same_ranks (he S)]
  exact hh S

theorem Realizes.pivotal_rank (h : Realizes K₀ P b M) (hd : Pivotal M D)
    (hf : 1<#D) : #D ≤ 2*b := by
  obtain ⟨n,hn,E,he⟩ := h.compress
  have ht := he.pivotal_rows hd hf
  rw [Fintype.card_fin] at ht
  omega

end Marking

end Switching

end QGCT.Cycles
