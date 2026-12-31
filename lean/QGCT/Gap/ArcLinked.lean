module

public import QGCT.Gap.ArcOrder

/-!
# A graph formula for the best order and the resultant gate lower bound

The maximum number of tests carrying a later change is the
number of rows minus the number of connected components. This
counts isolated tests as components as well.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable  {i j : Fin m}

variable {A : Screen n m} {P : Family A}

open SimpleGraph
variable {G : SimpleGraph (Fin m)}

def graph (A : Screen n m) (S : Pool n) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ ∃ f ∈ S, i ∈ A.active f ∧ j ∈ A.active f
  symm := ⟨fun _ _ ⟨he,f,hf,hi,hj⟩ => ⟨he.symm,f,hf,hj,hi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem self_linked (A : Screen n m) (S : Pool n) : Linked A S (graph A S) :=
  fun _ _ h => h.2

def rank (G : SimpleGraph (Fin m)) := m - Nat.card G.ConnectedComponent

theorem upper_order (A : Screen n m) (S : Pool n) (σ : Equiv.Perm (Fin m)) :
    (Family.after (A.permute σ) S).card ≤ rank (graph A S) := by
  let G := graph A S
  let V := Family.after (A.permute σ) S
  let cls := fun i => G.connectedComponentMk (σ i)
  have hs : Function.Surjective cls := by
    intro c
    obtain ⟨root,hr⟩ := roots G
    exact ⟨σ.symm (root c),by simpa [cls] using hr c⟩
  have he (c : G.ConnectedComponent) : ∃ i ∈ Vᶜ, cls i = c := by
    let U := univ.filter (fun i => cls i = c)
    obtain ⟨u,hu⟩ := hs c
    have hn : U.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    let i := U.min' hn
    have hi : cls i = c := (mem_filter.mp (U.min'_mem hn)).2
    refine ⟨i,mem_compl.mpr fun hh => ?_,hi⟩
    obtain ⟨f,hf,ha,j,hj,hb⟩ := Family.mem_after.mp hh
    have hadj : G.Adj (σ j) (σ i) := ⟨σ.injective.ne hj.ne,f,hf,
      (active_permute _ _ _ _).mp hb,(active_permute _ _ _ _).mp ha⟩
    have hjc : cls j = c :=
      (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).trans hi
    exact hj.not_ge (U.min'_le j (mem_filter.mpr ⟨mem_univ _,hjc⟩))
  choose v hv hcls using he
  have hin : Function.Injective (fun c => (⟨v c,hv c⟩ : ↥Vᶜ)) := by
    intro c d he
    exact (hcls c).symm.trans ((congrArg cls (congrArg Subtype.val he)).trans (hcls d))
  have hb := Nat.card_le_card_of_injective _ hin
  rw [Nat.card_eq_fintype_card (α:=↥Vᶜ),Fintype.card_coe,card_compl,Fintype.card_fin] at hb
  have hv := card_le_univ V
  rw [Fintype.card_fin] at hv
  change V.card ≤ m - Nat.card G.ConnectedComponent
  omega

theorem best_order (A : Screen n m) (S : Pool n) :
    IsGreatest (Set.range fun σ => (Family.after (A.permute σ) S).card) (rank (graph A S)) := by
  obtain ⟨σ,hσ⟩ := count_after (self_linked A S)
  exact ⟨⟨σ,le_antisymm (upper_order A S σ) hσ⟩,by rintro _ ⟨τ,rfl⟩; exact upper_order A S τ⟩

structure Demand (A : Screen n m) (S : Pool n) : Prop where
  wrong : ∀ f ∈ S, A.Wrong f
  live : ∀ f ∈ S, (A.active f).Nonempty
  antichain : ∀ f ∈ S, ∀ g ∈ S, A.active f ⊆ A.active g → A.active f = A.active g

theorem uniform_demand (hd : 0 < d) (hw : ∀ f ∈ S, A.Wrong f)
    (hl : ∀ f ∈ S, (A.active f).card = d) : Demand A S :=
  ⟨hw,fun f hf => card_pos.mp (hd.trans_eq (hl f hf).symm),
    fun f hf g hg he => eq_of_subset_of_card_le he (by rw [hl f hf,hl g hg])⟩

namespace Demand

variable (h : Demand A S)

include h

theorem permute (σ : Equiv.Perm (Fin m)) : Demand (A.permute σ) S := by
  refine ⟨h.wrong,?_,?_⟩
  · intro f hf
    obtain ⟨i,hi⟩ := h.live f hf
    exact ⟨σ.symm i,(active_permute _ _ _ _).mpr (by simpa using hi)⟩
  intro f hf g hg he
  have ha : A.active f ⊆ A.active g := by
    intro i hi
    obtain ⟨j,rfl⟩ := σ.surjective i
    exact (active_permute _ _ _ _).mp (he ((active_permute _ _ _ _).mpr hi))
  ext i
  rw [active_permute,active_permute,h.antichain _ hf _ hg ha]

theorem price (hl : Linked A S G) : ∃ p : SubmodPrice n 1, Nat.card S + rank G ≤ p.value S := by
  obtain ⟨σ,hσ⟩ := count_after hl
  let r := h.permute σ
  let P := Arc.antichain (A.permute σ) S r.wrong r.live r.antichain
  refine ⟨P.price,?_⟩
  change Nat.card P.select + rank G ≤ P.price.value P.select
  rw [P.total]
  exact Nat.add_le_add_left hσ _

theorem max_price (hl : Linked A S G) : ((Nat.card S + rank G:ℕ):ℝ) ≤ maximumPrice S := by
  obtain ⟨p,hp⟩ := h.price hl
  exact (Nat.cast_le.mpr hp).trans (by simpa using price_le_maximum p Nat.one_pos S)

theorem batches (hl : Linked A S G) (N : ℕ) :
    N*(Nat.card S + rank G) ≤ batchCost S N := by
  obtain ⟨p,hp⟩ := h.price hl
  exact (Nat.mul_le_mul_left N hp).trans (by simpa using price_le_batch p Nat.one_pos S N)

theorem circuit (hl : Linked A S G) : Nat.card S + rank G ≤ poolCost S := by
  simpa only [batchCost_one,one_mul] using h.batches hl 1

end Demand

end QGCT.Gap.Library.Arc
