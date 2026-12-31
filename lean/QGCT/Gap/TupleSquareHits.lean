module

public import QGCT.Gap.TupleSquare

/-!
# A new terminal pays for itself in recorded witnesses
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Tuple

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch
open Slices.Lift (batch_relative batch_inputs cost_from_inputs cost_mono)

variable {n d m N k b : ℕ} {S T : Pool n}


namespace Square

open Terminal renaming count → tally

variable {E H U V W : Pool n} {x y z : BooleanFunction n} {r a c : ℕ}
  {o : Op} {v : Fin (signature.Arity o) → BooleanFunction n}

variable {f : Code n → BooleanFunction n}


theorem gain (hf : Certifies E H f) (hv : ∀ i, v i ∈ U) (hx : applyGate o v ∈ E)
    (hn : applyGate o v ∉ U) :
    hits E H f U + 2 ≤ hits E H f (insert (applyGate o v) U) := by
  obtain ⟨a,ha,b,hb,hab,he,hg⟩ := hf U o v hv hx hn
  have hi : insert a (insert b (records E H f U)) ⊆ records E H f (insert (applyGate o v) U) := by
    have hm := pairs_mono H (Set.subset_insert (applyGate o v) U)
    apply Set.insert_subset
    · exact ⟨hm ha,by rw [Set.mem_preimage,he]; exact ⟨hx,Set.mem_insert _ _⟩⟩
    apply Set.insert_subset
    · exact ⟨hm hb,by rw [Set.mem_preimage,hg]; exact ⟨hx,Set.mem_insert _ _⟩⟩
    exact records_mono _ _ _ (Set.subset_insert _ _)
  have hn₁ : a ∉ insert b (records E H f U) := by
    rw [Set.mem_insert_iff]
    exact fun h => hn (he ▸ (h.resolve_left hab).2.2)
  have hn₂ : b ∉ records E H f U := fun h => hn (hg ▸ h.2.2)
  have hh := Set.ncard_mono hi
  rw [Set.ncard_insert_of_notMem hn₁,Set.ncard_insert_of_notMem hn₂] at hh
  exact hh

theorem difference (H : Pool n) (f : Code n → BooleanFunction n)
    (h : U ⊆ V) (ht : E ∩ V ⊆ U) :
    hits E H f V + tally H U * (tally H U + 1) ≤
      hits E H f U + tally H V * (tally H V + 1) := by
  have hi : records E H f V \ records E H f U ⊆ pairs H V \ pairs H U :=
    fun x hx => ⟨hx.1.1,fun hm => hx.2 ⟨hm,hx.1.2.1,ht hx.1.2⟩⟩
  have hh := Set.ncard_mono hi
  have hx := Set.ncard_sdiff_add_ncard_of_subset (records_mono E H f h)
  have hy := Set.ncard_sdiff_add_ncard_of_subset (pairs_mono H h)
  rw [pair_size,pair_size] at hy
  unfold hits
  omega

end Square

end QGCT.Gap.Tuple