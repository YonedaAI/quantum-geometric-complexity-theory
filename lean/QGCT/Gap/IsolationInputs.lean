module

public import QGCT.Gap.IsolationModels

/-!
# Initializing all active raw input colors

Shifts on fixed coordinates are irrelevant. Every free
coordinate fixed by the negative promise supplies a warning
by itself, even if its raw baseline is high.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Certificate

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z : Wire n}
  {A U V : Finset (Wire n)} {a : BitString n} {p : Program signature n k}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {b : BitString r}
  {W B : Finset (Wire r)} {q : Program signature r m}

variable {ρ : Slice n r} {q' : Program signature r k} {u v w : Wire r}
  {G : Finset (Wire n)} {F : Bool → Bool → Bool}


local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

def Aligned (ρ : Slice n r) (a : BitString n) (b : BitString r) :=
  ∀ j, a (ρ.free j) = b j

theorem source_model {i : Fin n} (hq : Aligned ρ a b) (hl : ρ.Live (source i)) :
    Models ρ b q W (source i ∘ shift a) := by
  rcases ρ.inputs i with ⟨c,hc⟩|⟨j,hj,hc⟩
  · exact (hl (fun s _ => (hc s).trans (hc _).symm)).elim
  refine ⟨source j ∘ shift b,⟨_,⟨.input j,rfl⟩,rfl⟩,?_⟩
  intro s _
  have h := hq j
  rw [hj] at h
  simp [source,shift,hc,h]

def charged (ρ : Slice n r) (A : Finset (Wire n)) (x : Wire n) :=
  if ρ.Cold x then 0 else extra A x

def liveFee (ρ : Slice n r) (A : Finset (Wire n)) (P : Scheme D) :=
  ∑ x ∈ P.all, charged ρ A x

theorem charged_le (ρ : Slice n r) (A : Finset (Wire n)) (x : Wire n) :
    charged ρ A x ≤ extra A x := by unfold charged; split <;> omega

theorem charge_live (A : Finset (Wire n)) (h : ρ.Live x) :
    charged ρ A x = extra A x := ite_eq_right h

theorem liveFee_le (ρ : Slice n r) (A : Finset (Wire n)) (P : Scheme D) :
    liveFee ρ A P ≤ fee A P := sum_le_sum (fun _ _ => charged_le _ _ _)

theorem liveFee_split (ρ : Slice n r) (A : Finset (Wire n)) (P : Scheme D) :
    liveFee ρ A P = (∑ x ∈ base n, charged ρ A x) + ∑ x ∈ P.gates, charged ρ A x :=
  sum_union (disjoint_left.mpr (fun _ hx hg => P.fresh _ hg hx))

theorem input_live (W : Finset (Wire r)) (h : ∀ i, source i ∘ shift a ∈ A)
    (hq : Aligned ρ a b) (hU : U ⊆ base n) :
    ∃ m, ∃ q : Program signature r m, m ≤ ∑ x ∈ U, charged ρ A x ∧ q.cost bcost = 0 ∧
      ∀ x ∈ U, ρ.Live x → Supplies ρ A b q W x := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,.empty,by simp,rfl,by simp⟩
  | @insert x U hx ih =>
    obtain ⟨m,q,hm,hc,hp⟩ := ih ((subset_insert _ _).trans hU)
    obtain ⟨i,rfl⟩ := mem_base.mp (hU (mem_insert_self _ _))
    rw [sum_insert hx]
    by_cases hl : ρ.Live (source i)
    · obtain ⟨k,q',hq',hs,hk,he⟩ := (source_model (q:=q) (W:=W) hq hl).orient (h i)
      rw [source_shift] at hs hk
      rw [charge_live A hl]
      refine ⟨k,q',by omega,he.trans hc,?_⟩
      intro y hy hly
      rcases mem_insert.mp hy with rfl|hy
      · exact hs
      exact (hp _ hy hly).mono hq' Finset.Subset.rfl
    refine ⟨m,q,by omega,hc,?_⟩
    intro y hy hly
    rcases mem_insert.mp hy with rfl|hy
    · exact (hl hly).elim
    exact hp _ hy hly

theorem input_program (W : Finset (Wire r)) (h : ∀ i, source i ∘ shift a ∈ A)
    (hq : Aligned ρ a b) (hU : U ⊆ base n) :
    ∃ m, ∃ q : Program signature r m, m ≤ ∑ x ∈ U, extra A x ∧ q.cost bcost = 0 ∧
      ∀ x ∈ U, ρ.Live x → Supplies ρ A b q W x := by
  obtain ⟨m,q,hm,hc,hp⟩ := input_live W h hq hU
  exact ⟨m,q,hm.trans (sum_le_sum fun _ _ => charged_le _ _ _),hc,hp⟩

theorem initial (h : ∀ i, source i ∘ shift a ∈ A) (hq : Aligned ρ a b) :
    Realizes ρ A b ∅ (ρ.hidden.card + ∑ x ∈ base n, charged ρ A x) ρ.hidden.card := by
  let W := ρ.hidden.image (fun i => source i ∘ shift b)
  obtain ⟨m,q,hm,hc,hp⟩ := input_live W h hq Finset.Subset.rfl
  have hw : W.card ≤ ρ.hidden.card := card_image_le
  refine ⟨m,q,W,⟨?_,?_,?_,by simpa using hp⟩,by omega,by omega⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact ⟨_,⟨.input i,rfl⟩,rfl⟩
  · intro s hs w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    simp [shift,source,ground,(mem_filter.mp hi).2 s hs]
  intro x hx hh s hs
  rw [union_empty] at hx
  obtain ⟨i,rfl⟩ := mem_base.mp hx
  rcases ρ.inputs i with ⟨c,hc⟩|⟨j,_,hj⟩
  · exact (hc s).trans (hc _).symm
  have hu : j ∈ ρ.hidden := mem_filter.mpr ⟨mem_univ _,fun t ht => by
    simpa [source,hj,ground] using hh t ht⟩
  simpa [source,shift,hj] using hs _ (mem_image_of_mem (fun i => source i ∘ shift b) hu)

end QGCT.Gap.PairTests.Isolation.Certificate
