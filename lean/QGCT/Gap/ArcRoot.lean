module

public import QGCT.Gap.ArcPrune

/-!
# Rooted certificates with a free insertion

Choose the root first, then visit the remaining tests in order
of graph distance from that root. On a connected graph every
non-root test is paid at the target.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Arc

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {i j : Fin m}

variable {A : Screen n m} {P : Family A}

open SimpleGraph
variable {G : SimpleGraph (Fin m)}

structure Rooted (A : Screen n m) (S : Pool n) (r : Fin m) where
  price : SubmodPrice n 1
  total : Nat.card S + (m-1) ≤ price.value S
  free : ∀ (T : Pool n) (f : BooleanFunction n), f ∉ S →
    (A.active f = ∅ ∨ ∃ g ∈ T, A.active f ⊆ A.active g ∧ r ∈ A.active f) →
    price.value (insert f T) ≤ price.value T

def Demand.root (h : Demand A S) (hl : Linked A S G) (hc : G.Connected) (r : Fin m) :
    Rooted A S r := by
  let d (i : Fin m) := G.dist i r
  let σ := Tuple.sort d
  let q := h.permute σ
  let P := Arc.antichain (A.permute σ) S q.wrong q.live q.antichain
  have lt (i : Fin m) (hi : i ≠ σ.symm r) : G.dist (σ (σ.symm r)) r < d (σ i) := by
    have hn : σ i ≠ r := fun he => hi (σ.injective (by simpa using he))
    obtain ⟨j,_,hj⟩ := nearer (hc _ _) hn
    simp only [Equiv.apply_symm_apply,dist_self]
    exact lt_of_le_of_lt (Nat.zero_le _) hj
  refine ⟨P.pruned (σ.symm r),P.pruned_full _ ?_,?_⟩
  · intro i hi
    have hn : σ i ≠ r := fun he => hi (σ.injective (by simpa using he))
    obtain ⟨v,he,hv⟩ := nearer (hc _ _) hn
    obtain ⟨j,rfl⟩ := σ.surjective v
    obtain ⟨f,hf,ha,hb⟩ := hl _ _ he
    exact Family.mem_after.mpr ⟨f,hf,(active_permute _ _ _ _).mpr ha,
      j,lt_of_not_ge (fun hu => hv.not_ge (Tuple.monotone_sort d hu)),
      (active_permute _ _ _ _).mpr hb⟩
  intro T f hf hh
  apply P.pruned_free _ hf
  intro i hi ha
  have hb := (active_permute _ _ _ _).mp ha
  rcases hh with he | ⟨g,hg,hu,hr⟩
  · rw [he] at hb
    exact (notMem_empty _ hb).elim
  apply P.later hg ((active_permute _ _ _ _).mpr (hu hb))
    ((active_permute _ _ _ (σ.symm r)).mpr (by simpa using hu hr))
  exact lt_of_not_ge (fun he => (lt _ hi).not_ge (Tuple.monotone_sort d he))

end QGCT.Gap.Library.Arc
