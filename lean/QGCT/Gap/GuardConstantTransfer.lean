module

public import QGCT.Gap.GuardConstantReserve

/-!
# A general extension from varying outputs to arbitrary outputs

When the old and new pools have a shifted count theorem
after removing constants, the reverse implication also
holds for arbitrary pools having the required constant
outputs. One old input is enough.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Constants

variable {p : Program signature n k} {q : Program signature n m} {i d : ℕ}
  {s : Program signature r i} {u v : Wire n} {c : Bool}


open Pack (Raw)

theorem restore {V : Pool n} (hr : 0 < r) (hc : colors U ⊆ colors V)
    (h : ∀ k b t, Raw (varying V) k b t →
      ∃ j i, k = j + d ∧ b = i + d ∧ Raw (varying U) j i t)
    {k b t : ℕ} (hp : Raw V k b t) :
    ∃ j i, k = j + d ∧ b = i + d ∧ Raw U j i t := by
  obtain ⟨p,hp,rfl,rfl⟩ := hp
  obtain ⟨m,q,hq⟩ := split_program p
  have hu : varying V ⊆ available interpretation q := fun _ h => hq.clean _ (hp h.1) h.2
  obtain ⟨j,i,hj,hi,s,hs,hb,ht⟩ := h m _ _ ⟨q,hu,rfl,rfl⟩
  obtain ⟨l,z,hz,hw,hk,he⟩ := hq.replay hr s ht.ge
  refine ⟨l,z.cost bcost,by omega,?_,z,?_,rfl,?_⟩
  · have := he bcost
    omega
  · intro f hf
    by_cases ha : Static f
    · obtain ⟨c,rfl⟩ := ha
      exact hw c (hp (mem_colors.mp (hc (mem_colors.mpr hf))))
    exact hz (hs ⟨hf,ha⟩)
  have := he notCost
  omega

end Constants

end QGCT.Gap.PairTests.Isolation.Guard
