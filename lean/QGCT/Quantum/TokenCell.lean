module

public import QGCT.Quantum.CompleteCrossing
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# A five-vertex cell for set intersection

There is one cell per row i and a cyclic list of ports indexed by p.
A single distinguished vertex can enter the far end of any one cell.
The only variable edges are port p to c i, controlled by X i p, and
d i to the next port, controlled by Y i p. A tour forces a common pair
even when arbitrarily many entries in both tables are enabled.
-/

@[expose] public section

noncomputable section

open Finset Equiv

namespace QGCT.Quantum.Token

inductive Node (I P : Type) where
  | b : I → Node I P
  | c : I → Node I P
  | d : I → Node I P
  | e : I → Node I P
  | f : I → Node I P
  | port : P → Node I P
  | token : Node I P
  deriving DecidableEq, Fintype

open Node

variable {I P : Type}

def nodeEquiv : Node I P ≃ I ⊕ I ⊕ I ⊕ I ⊕ I ⊕ P ⊕ Unit where
  toFun
    | b i => .inl i
    | c i => .inr (.inl i)
    | d i => .inr (.inr (.inl i))
    | e i => .inr (.inr (.inr (.inl i)))
    | f i => .inr (.inr (.inr (.inr (.inl i))))
    | port p => .inr (.inr (.inr (.inr (.inr (.inl p)))))
    | token => .inr (.inr (.inr (.inr (.inr (.inr ())))))
  invFun
    | .inl i => b i
    | .inr (.inl i) => c i
    | .inr (.inr (.inl i)) => d i
    | .inr (.inr (.inr (.inl i))) => e i
    | .inr (.inr (.inr (.inr (.inl i)))) => f i
    | .inr (.inr (.inr (.inr (.inr (.inl p))))) => port p
    | .inr (.inr (.inr (.inr (.inr (.inr _))))) => token
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with _ | (_ | (_ | (_ | (_ | (_ | _))))) <;> rfl

theorem card (I P : Type) [Fintype I] [Fintype P] :
    Fintype.card (Node I P) = 5*Fintype.card I + Fintype.card P + 1 := by
  rw [Fintype.card_congr nodeEquiv]
  simp only [Fintype.card_sum,Fintype.card_unit]
  omega

inductive Arc (σ : Perm P) (X Y : I → P → Bool) : Node I P → Node I P → Prop where
  | bc (i) : Arc σ X Y (b i) (c i)
  | cb (i) : Arc σ X Y (c i) (b i)
  | cd (i) : Arc σ X Y (c i) (d i)
  | de (i) : Arc σ X Y (d i) (e i)
  | ed (i) : Arc σ X Y (e i) (d i)
  | ef (i) : Arc σ X Y (e i) (f i)
  | fe (i) : Arc σ X Y (f i) (e i)
  | bb (i j) : Arc σ X Y (b i) (b j)
  | fb (i j) : Arc σ X Y (f i) (b j)
  | bt (i) : Arc σ X Y (b i) token
  | ft (i) : Arc σ X Y (f i) token
  | tf (i) : Arc σ X Y token (f i)
  | link (p) : Arc σ X Y (port p) (port (σ p))
  | incoming (i p) (h : X i p = true) : Arc σ X Y (port p) (c i)
  | outgoing (i p) (h : Y i p = true) : Arc σ X Y (d i) (port (σ p))

def Tour (σ : Perm P) (X Y : I → P → Bool) : Prop :=
  ∃ ρ : Perm (Node I P), ρ.IsCycleOn Set.univ ∧ ∀ v, Arc σ X Y v (ρ v)

variable [Fintype I] [Fintype P] {σ : Perm P} {X Y : I → P → Bool}
    {ρ : Perm (Node I P)}

private lemma no_two (hc : ρ.IsCycleOn Set.univ) {x y : Node I P} (hx : x ≠ token)
    (hy : y ≠ token) (h : ρ x = y) (h' : ρ y = x) : False := by
  have hf (z) (hz : z = x ∨ z = y) : ρ z = x ∨ ρ z = y := by
    rcases hz with rfl | rfl
    · exact Or.inr h
    · exact Or.inl h'
  exact (CompleteCrossing.propagate _ hf (Or.inl rfl)
    (hc.2 (Set.mem_univ x) (Set.mem_univ token))).elim
    (fun he => hx he.symm) (fun he => hy he.symm)

private lemma incoming_of_token (hc : ρ.IsCycleOn Set.univ)
    (h : ∀ v, Arc σ X Y v (ρ v)) {i : I} (ht : ρ token = f i) :
    ∃ p, ρ (port p) = c i ∧ X i p = true := by
  have he : ρ (e i) = d i := by
    generalize hh : ρ (e i) = v
    have ha := h (e i)
    rw [hh] at ha
    cases ha with
    | ed => rfl
    | ef => cases ρ.injective (hh.trans ht.symm)
  have hcb : ρ (c i) = b i := by
    generalize hh : ρ (c i) = v
    have ha := h (c i)
    rw [hh] at ha
    cases ha with
    | cb => rfl
    | cd => cases ρ.injective (hh.trans he.symm)
  obtain ⟨v,hv⟩ := ρ.surjective (c i)
  have ha := h v
  rw [hv] at ha
  cases ha with
  | bc => exact (no_two hc (by simp) (by simp) hcb hv).elim
  | incoming i p hx => exact ⟨p,hv,hx⟩

private lemma token_of_outgoing (hc : ρ.IsCycleOn Set.univ)
    (h : ∀ v, Arc σ X Y v (ρ v)) {i : I} {p : P}
    (hd : ρ (d i) = port p) : ρ token = f i := by
  have hfe : ρ (f i) = e i := by
    obtain ⟨v,hv⟩ := ρ.surjective (e i)
    have ha := h v
    rw [hv] at ha
    cases ha with
    | de => cases hd.symm.trans hv
    | fe => exact hv
  obtain ⟨v,hv⟩ := ρ.surjective (f i)
  have ha := h v
  rw [hv] at ha
  cases ha with
  | ef => exact (no_two hc (by simp) (by simp) hfe hv).elim
  | tf => exact hv

theorem common_pair (h : Tour σ X Y) : ∃ i p, X i p = true ∧ Y i p = true := by
  obtain ⟨ρ,hc,hs⟩ := h
  obtain ⟨i,ht⟩ : ∃ i, ρ token = f i := by
    have ha := hs token
    generalize hh : ρ token = v at *
    cases ha with
    | tf i => exact ⟨i,rfl⟩
  obtain ⟨p,hp,hx⟩ := incoming_of_token hc hs ht
  obtain ⟨v,hv⟩ := ρ.surjective (port (σ p))
  have ha := hs v
  rw [hv] at ha
  generalize hq : σ p = q at hv ha
  cases ha with
  | link q =>
    obtain rfl := σ.injective hq
    cases hp.symm.trans hv
  | outgoing j q hy =>
    obtain rfl := σ.injective hq
    obtain rfl := Node.f.inj (ht.symm.trans (token_of_outgoing hc hs hv))
    exact ⟨_,_,hx,hy⟩

end QGCT.Quantum.Token
