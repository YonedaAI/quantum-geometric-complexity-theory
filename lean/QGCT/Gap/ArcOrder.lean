module

public import QGCT.Gap.ArcPrice
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Reordering tests to cover every non-root vertex

If two tests are both active on some selected output, put an edge
between them. Order tests by distance from one representative of
each connected component. Every non-root test now has an earlier
neighbor, and therefore contributes one unit to the price.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {g h : BooleanFunction n} {i j : Fin m}

variable {A : Screen n m} {P : Family A}

open SimpleGraph
variable {G : SimpleGraph (Fin m)}

def Screen.permute (A : Screen n m) (σ : Equiv.Perm (Fin m)) : Screen n m where
  base := A.base
  sign := A.sign
  row i := A.row (σ i)
  oriented i j := A.oriented i (σ j)
  disjoint i _ _ hj hk := σ.injective (A.disjoint i _ _ hj hk)

theorem active_permute (A : Screen n m) (σ : Equiv.Perm (Fin m)) (f : BooleanFunction n) (i) :
    i ∈ (A.permute σ).active f ↔ σ i ∈ A.active f := by simp [Screen.permute]

def Linked (A : Screen n m) (S : Pool n) (G : SimpleGraph (Fin m)) :=
  ∀ i j, G.Adj i j → ∃ f ∈ S, i ∈ A.active f ∧ j ∈ A.active f

theorem nearer (h : G.Reachable i j) (hn : i ≠ j) :
    ∃ k, G.Adj i k ∧ G.dist k j < G.dist i j := by
  obtain ⟨p,hp⟩ := h.exists_walk_length_eq_dist
  cases p with
  | nil => exact (hn rfl).elim
  | cons e w =>
    exact ⟨_,e,(SimpleGraph.dist_le w).trans_lt (by rw [← hp,Walk.length_cons]; omega)⟩

theorem roots (G : SimpleGraph (Fin m)) :
    ∃ root : G.ConnectedComponent → Fin m, ∀ c, G.connectedComponentMk (root c) = c := by
  have hh (c : G.ConnectedComponent) : ∃ v, G.connectedComponentMk v = c :=
    (ConnectedComponent.exists (p:=fun v => v = c)).mp ⟨c,rfl⟩
  choose root hr using hh
  exact ⟨root,hr⟩

theorem ordering (G : SimpleGraph (Fin m)) :
    ∃ (σ : Equiv.Perm (Fin m)) (root : G.ConnectedComponent → Fin m), ∀ i,
      σ i = root (G.connectedComponentMk (σ i)) ∨ ∃ j < i, G.Adj (σ i) (σ j) := by
  obtain ⟨root,hr⟩ := roots G
  let p (i : Fin m) := root (G.connectedComponentMk i)
  let d (i : Fin m) := G.dist i (p i)
  let σ := Tuple.sort d
  refine ⟨σ,root,fun i => or_iff_not_imp_left.mpr fun hn => ?_⟩
  have hh : G.Reachable (σ i) (p (σ i)) := ConnectedComponent.exact (hr _).symm
  obtain ⟨v,he,hv⟩ := nearer hh hn
  obtain ⟨j,rfl⟩ := σ.surjective v
  refine ⟨j,lt_of_not_ge fun hij => ?_,he⟩
  have hp : p (σ i) = p (σ j) := congrArg root
    (ConnectedComponent.connectedComponentMk_eq_of_adj he)
  have hu : d (σ i) ≤ d (σ j) := Tuple.monotone_sort d hij
  unfold d at hu
  rw [← hp] at hu
  exact hv.not_ge hu

theorem count_after (h : Linked A S G) : ∃ σ : Equiv.Perm (Fin m),
    m - Nat.card G.ConnectedComponent ≤ (Family.after (A.permute σ) S).card := by
  obtain ⟨σ,root,hr⟩ := ordering G
  let V := Family.after (A.permute σ) S
  let r (i : Fin m) := G.connectedComponentMk (σ i)
  have hh (i : Fin m) (hi : i ∈ Vᶜ) : σ i = root (r i) := by
    rcases hr i with e|⟨j,hj,he⟩
    · exact e
    obtain ⟨f,hf,hu,hv⟩ := h _ _ he
    exact (mem_compl.mp hi (Family.mem_after.mpr ⟨f,hf,(active_permute _ _ _ _).mpr hu,
      j,hj,(active_permute _ _ _ _).mpr hv⟩)).elim
  have hin : Function.Injective (fun i : ↥Vᶜ => r i.val) := by
    intro i j he
    exact Subtype.ext (σ.injective ((hh _ i.property).trans
      ((congrArg root he).trans (hh _ j.property).symm)))
  have hb := Nat.card_le_card_of_injective _ hin
  rw [Nat.card_eq_fintype_card,Fintype.card_coe,card_compl,Fintype.card_fin] at hb
  exact ⟨σ,by change m - Nat.card G.ConnectedComponent ≤ V.card; omega⟩

end QGCT.Gap.Library.Arc
