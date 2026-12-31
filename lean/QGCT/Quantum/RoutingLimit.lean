module

public import QGCT.Quantum.RoutingBalance

/-!
# Literal addressing through directed Hamiltonian cycle has density at most five eighths

The proof splits the tour exposing a least-deficient present entry into the overlap and its complement. Interlacing and balance charge disjoint sets of row and column indices.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics Equiv Relation

namespace QGCT.Quantum.Routing

variable {m : ℕ} {π ρ : Perm (Fin m)} {a b x y p q : Fin m}

variable {A : Fin m → Fin m → Prop}

open scoped Classical

lemma minimum (ha : ∃ p q, A p q) :
    ∃ a b, A a b ∧ ∀ p q, A p q →
      missing (flip A) a + missing A b ≤ missing (flip A) p + missing A q := by
  let E := univ.filter (fun e : Fin m × Fin m => A e.1 e.2)
  obtain ⟨p,q,h⟩ := ha
  obtain ⟨⟨a,b⟩,he,hmin⟩ := E.exists_min_image
    (fun e => missing (flip A) e.1 + missing A e.2)
    ⟨(p,q),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  exact ⟨a,b,(mem_filter.mp he).2,fun p q he => hmin (p,q) (mem_filter.mpr ⟨mem_univ _,he⟩)⟩

/-- At a minimum-deficit edge, split the other positions into k positions
outside the overlap and m−1−k positions inside it. -/
theorem Forced.bound (h : Forced A a b π)
    (hl : ∀ p q, A p q →
      missing (flip A) a + missing A b ≤ missing (flip A) p + missing A q) :
    ∃ k t, k+t+1 = m ∧ k*k+t*m ≤ 2*holes A := by
  let P := univ.erase a
  let T := overlap A a b π
  let U := P \ T
  have sub : T ⊆ P := fun x hx =>
    mem_erase.mpr ⟨(mem_overlap.mp hx).1,mem_univ x⟩
  have add : P.card+1 = m := by
    simpa only [card_univ,Fintype.card_fin,P] using card_erase_add_one (mem_univ a)
  have eq : U.card+T.card = P.card := card_sdiff_add_card_eq_card sub
  have hk : U.card ≤ missing (flip A) a + missing A b := by
    have : m ≤ T.card + missing (flip A) a + missing A b + 1 := overlap_count
    omega
  have ht : T.card*(P.card+1) ≤ (∑ x ∈ T, loss A π x)+loss A π a :=
    h.charge P (notMem_erase _ _)
  rw [add] at ht
  have hu := loss_square (π := π) U (fun p q e => hk.trans (hl p q e))
  refine ⟨U.card,T.card,by omega,?_⟩
  calc
    _ ≤ (∑ x ∈ P \ T, loss A π x)+((∑ x ∈ T, loss A π x)+loss A π a) :=
      Nat.add_le_add hu ht
    _ = _ := by
      rw [← add_assoc,sum_sdiff sub,add_comm,← total_loss A π]
      exact add_sum_erase univ (loss A π) (mem_univ a)

/-- The eightfold number of missing entries is at least 3m²−4m. -/
theorem Programmable.limit (h : Programmable A) : 3*m*m ≤ 8*holes A + 4*m := by
  by_cases he : ∃ p q, A p q
  · obtain ⟨a,b,e,hmin⟩ := minimum he
    obtain ⟨π,hπ⟩ := h a b e
    obtain ⟨k,t,hm,hl⟩ := hπ.bound hmin
    have hsq : 4*k*m ≤ 4*k*k+m*m := by
      zify
      nlinarith only [sq_nonneg ((2:ℤ)*k-m)]
    nlinarith only [hsq,hl,congrArg (fun x => x*m) hm]
  push Not at he
  have : holes A = m*m := by simp [holes,missing,gaps,he]
  rw [this]
  nlinarith

/-- Every bit of a table is addressed by a pinning of the same
complement, with no promise or encoding on the table contents. -/
theorem Table.limit {S : Finset (Fin (m*m))} (h : Table S (directedHamiltonian m)) :
    8*S.card ≤ 5*m*m + 4*m := by
  have := holes_count S
  have := h.forced.limit
  nlinarith

end QGCT.Quantum.Routing
