module

public import QGCT.Quantum.EchoAmplify

/-!
# One group for each physical wire
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Echo

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics

variable {n m : ℕ} {C : Circuit signature n 1} {i j : Fin n}
    {g q : Fin C.size} {w : Wire n C.size} {x y z : BitString n}

open scoped Classical

variable {J : Type} [Fintype J] {f : BooleanFunction n}
    {r h : ℕ} {x' y' : J → Bool} {S : Finset J}


lemma site_bound (C : Circuit signature n 1) : Fintype.card (Site C) ≤ n+3*C.size := by
  rw [Fintype.card_sum,Fintype.card_congr (Wire.equiv n C.size),
    Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
  have := slot_bound C
  omega

private lemma next_ball {V : Type} {G : Venue V 6} {u v w : V} {t : ℕ}
    (h : v ∈ G.ball u t) (e : w ∈ G.near v) : w ∈ G.ball u (t+1) :=
  mem_biUnion.mpr ⟨v,h,e⟩

private lemma orbit (C : Circuit signature n 1) (u : Site C) (t : ℕ) :
    (rotate C (source C u)^t) u ∈ copies C (source C u) ∧
    (rotate C (source C u)^t) u ∈ (venue C).ball u t := by
  induction t with
  | zero => simp [Venue.ball]
  | succ t ih =>
    rw [pow_succ',Perm.mul_apply]
    refine ⟨(cyclic C _).apply_mem_iff.mpr ih.1,next_ball ih.2 ?_⟩
    let v := (rotate C (source C u)^t) u
    have h : rotate C (source C u) v = ahead C v := by rw [ahead,copies_iff.mp ih.1]
    exact h.symm ▸ (show ahead C v ∈ (venue C).near v from
      mem_insert_of_mem (mem_insert_self _ _))

theorem clustered (C : Circuit signature n 1) : Clustered (venue C) (source C) := by
  intro u v he
  have hu : u ∈ copies C (source C u) := copies_iff.mpr rfl
  have hv : v ∈ copies C (source C u) := copies_iff.mpr he.symm
  obtain ⟨t,ht,h⟩ := (cyclic C _).exists_pow_eq hu hv
  rw [← h]
  exact (venue C).mono _ ht.le (orbit C u t).2

end QGCT.Quantum.Echo
