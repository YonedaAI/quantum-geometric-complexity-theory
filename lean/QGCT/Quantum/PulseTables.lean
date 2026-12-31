module

public import QGCT.Quantum.PulseMajority

/-!
# Directed palettes for arbitrary labeled token tables
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Pulse

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo QGCT.Quantum.Token

variable {m a b r : ℕ} [NeZero a] {C : Circuit signature (m*m) 1}
    {σ : Perm (Fin b)} {i j : Fin a × Fin b}

open scoped Classical

variable (g : Node (Fin a) (Fin b) ≃ Fin m) (hσ : σ.IsCycleOn Set.univ)

def table (u : Mode a b) :=
  paired (shift g u.1) (cycle σ u) (cyclic hσ u)

omit [NeZero a] in
lemma paired_data : Paired (paired g σ hσ) := by
  refine ⟨apart g σ,?_⟩
  intro x y k hn
  by_contra! h
  exact hn (diag_congr g σ k
    (fun j e => by_contra fun h' => (h j h').1 e)
    (fun j e => by_contra fun h' => (h j h').2 e))

lemma table_left (u : Mode a b) (i : Fin a × Fin b) :
    (table g hσ u).left i = first g i := rfl

lemma table_right (u : Mode a b) (i : Fin a × Fin b) :
    (table g hσ u).right i = second g (1 : Perm (Fin b)) (target σ u i) := rfl

lemma table_loops (u : Mode a b) :
    loops C (table g hσ u) r =
      hits (first g) (second g (1 : Perm (Fin b))) σ (short C r) u := rfl

def Ready {n : ℕ} {f : BooleanFunction n} {J : Type}
    (C : Circuit signature n 1) (T : Test f J) (r p : ℕ) :=
  Paired T ∧ ∃ S : Finset J, n ≤ 44*S.card ∧ Palette C T r p S

theorem rich {p : ℕ} (hp : 0 < p) (hb : 2 ≤ b) (hm : m*m ≤ 22*(a*b))
    (hs : 16*(C.size*4^r) ≤ (a*b)*(a*b)) (ht : 8*(C.size*4^r) ≤ p*(a*b)) :
    ∃ U : Finset (Mode a b), Fintype.card (Mode a b) ≤ 2*U.card ∧
      ∀ u ∈ U, Ready C (table g hσ u) r p := by
  obtain ⟨U,hU,hu⟩ := majority hb hσ (first_inj g) (second_inj g (1 : Perm (Fin b)))
    ((Nat.mul_le_mul_left 16 (short_count C r)).trans hs)
  refine ⟨U,hU,?_⟩
  intro u h
  have hJ : Fintype.card (Fin a × Fin b) = a*b := by simp
  have hr : Function.Injective (table g hσ u).right := second_inj _ _
  obtain ⟨S,hS,hc⟩ := palette hp (by rw [hJ];exact ht) hr
    (C:=C) (r:=r) (by rw [hJ,table_loops];exact hu _ h)
  rw [hJ] at hS
  exact ⟨paired_data _ _,S,by omega,hc⟩

end QGCT.Quantum.Pulse
