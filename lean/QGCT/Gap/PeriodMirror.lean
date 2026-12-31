module

public import QGCT.Gap.PeriodStar

/-!
# Matching both the output count and the price

For every integral price d in the feasible range for k outputs,
one star and some disjoint singletons realize the same count
and price, with both finite errors identically zero.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Determinants

open scoped Classical Matrix
open Matrix Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n m b N : ℕ} {F : Family n}

namespace Copies

variable {k d : ℕ}

structure ExactCopy (F : Family n) (k d : ℕ) : Prop where
  count : F.card = k
  optimum : maximumPrice (outputs F) = d
  batch : ∀ N, batchCost (outputs F) N = N*d
  paid : ∀ N, payment (outputs F) N = N*d

theorem mirror (h₁ : k+1 ≤ d) (h₂ : d ≤ 2*k) :
    ∃ F : Family (2*d-k), ExactCopy F k d := by
  let s := d-(k+1)
  let t := 2*k+1-d
  have hs : s+t = k := by unfold s t; omega
  have ht : 2*s+(t+1) = d := by unfold s t; omega
  have hn : 3*s+(t+2) = 2*d-k := by omega
  obtain ⟨G,hg,he⟩ := star (show 0 < t by unfold t; omega)
  rw [← hn]
  let F := Block.direct (copies solo s) G
  have hb (N) : batchCost (outputs F) N = N*d := by
    rw [Block.batch,batch,(solo_exact N).1,(he N).1,← ht]
    ring
  have hp (N) : payment (outputs F) N = N*d := by
    rw [payment_direct,price,(solo_exact N).2,(he N).2,← ht]
    ring
  refine ⟨F,?_,rate F d (by simpa using hb 1) (by simpa using hp 1),hb,hp⟩
  rw [Block.card,count,show solo.card = 1 from card_singleton _,mul_one,hg,hs]

theorem copy_of_price (hf : F.Nonempty) (hp : maximumPrice (outputs F) = d) :
    ∃ G : Family (2*d-F.card), ExactCopy G F.card d := by
  obtain ⟨hl,hu⟩ := price_range hf hp
  exact mirror hl hu

structure Adjusted (F : Family n) (k d : ℕ) (A : Family m) : Prop where
  count : A.card = 2*(F.card+k)
  maximum : maximumPrice (outputs A) = 2*(maximumPrice (outputs F) + d)
  batch : ∀ N, batchCost (outputs A) N = 2*(batchCost (outputs F) N + N*d)
  paid : ∀ N, payment (outputs A) N = 2*(payment (outputs F) N + N*d)

theorem adjust (F : Family n) (h₁ : k+1 ≤ d) (h₂ : d ≤ 2*k)
    (hm : (n+(2*d-k))*2 ≤ m) :
    ∃ A : Family m, Adjusted F k d A := by
  obtain ⟨G,g⟩ := mirror h₁ h₂
  obtain ⟨A,h⟩ := extend (copies (Block.direct F G) 2) hm
  refine ⟨A,?_,?_,?_,?_⟩
  · rw [h.count,count,Block.card,g.count]
  · rw [h.price,maximum,Block.maximum,g.optimum]
    norm_num
  · exact fun N => by rw [h.batch,batch,Block.batch,g.batch]
  exact fun N => by rw [h.paid,price,payment_direct,g.paid]

end Copies

end QGCT.Gap.Cover.Determinants
