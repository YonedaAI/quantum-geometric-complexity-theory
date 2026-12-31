module

public import QGCT.Quantum.TowerLayer

/-!
# Arbitrary local tests at the same projected coordinate
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon Equiv Equiv.Perm

variable {m k t d l : ℕ} {J : Type} {D E X W B H F : Finset (Fin m)}
    {p a b u v q : Fin m} {L S T : Finset (Fin (m*m))}
    {read : J → BitString (m*m) → Bool} {i j : Fin (m*m)}
    {z x y : BitString (m*m)}
    {π : BitString (m*m) → Prop}

open scoped Classical

variable {M : Fin (m*m) → Finset (Fin (m*m))}

/-- A late variation can expose the chosen coordinate on an entire subcube.
Every further eligible coordinate with the indicated flags remains free. -/
def Projected (π : BitString (m*m) → Prop) (B : Finset (Fin m))
    (R : Marks F l) (L : Finset (Fin (m*m)))
    (M : Fin (m*m) → Finset (Fin (m*m))) (v x : BitString (m*m)) :=
  π x ∧ (Fixed x v (internal B \ loops F) →
    ∃ T ⊆ L, (∀ j ∈ T, Fixed x v (M j)) ∧
      ∀ i ∈ eligible B, Fixed x v (R.flags i) →
        ∃ y, π y ∧ Varies x y T ∧
          ∀ U ⊆ eligible B, (∀ j ∈ U, Fixed x v (R.flags j)) →
            ∀ u, Varies y u U → π u ∧ directedHamiltonian m u = u i)

variable {r : Fin m → Prop} {A : Device D X q ∅ S (agenda X E p r)}

lemma can_project (h : carries A π W F z) (x : BitString (m*m))
    (hi : i ∈ arcInputs m) (he : i ∈ internal X) :
    ∃ y, π y ∧ Varies (packet A W F z none x) y S ∧
      ∀ U ⊆ internal X, ∀ u, Varies y u U → π u ∧ directedHamiltonian m u = u i := by
  let s : modes X := some ⟨i,mem_inter.mpr ⟨hi,he⟩⟩
  refine ⟨_,(h s x).1,switch_packet _ _,?_⟩
  intro U hu u hv
  have eq : packet A W F z s (mix U u x) = u := by
    funext j
    by_cases hj : j ∈ U
    · exact (own_packet _ (hu hj)).trans (by simp [mix,hj])
    exact (input_packet _ (by simp [mix,hj])).trans (hv _ hj)
  have hz := h s (mix U u x)
  have hi' := own_packet (A:=A) (W:=W) (F:=F) (z:=z) (x:=mix U u x) s he
  rw [eq] at hz hi'
  exact ⟨hz.1,hz.2.trans hi'.symm⟩

/-- Install a new address layer whose default mode returns to the old
subproblem. Earlier promises hold in every mode of this layer. -/
theorem Lift.refine (h : Lift π B F k) (R : Marks F l)
    (hB : B ⊆ H) (hH : H.card ≤ t)
    (hs : ∀ i ∈ L, (vertices (M i)).card ≤ t) (hn : ∀ i ∈ L, i ∉ M i)
    (hf : ∀ i ∈ L, Disjoint (M i) (loops F))
    (ho : Offers L (fun i => vertices (M i)) H (size (spread d l t) t))
    (hk : size (spread d l t) t ≤ k) (hm : k+k ≤ m) (v : BitString (m*m)) :
    Lift (Projected π H R L M v) H (F \ R.pool) d := by
  intro E he hd p hp r
  let X := R.region E H
  have heX : E ⊆ X := R.sub
  have hx : X.card ≤ spread d l t :=
    (R.card E H).trans (Nat.add_le_add he (Nat.mul_le_mul_right _ (Nat.add_le_add he hH)))
  obtain ⟨q,D,W,ht,hc,T,hT,A,hA⟩ := before_program (read:=agenda X E p r) hx (R.apart hd)
    hH ho hs (hk.trans (by omega)) v (fun _ a b => select_mode heX hp a b r)
  obtain ⟨z,hz⟩ := h.carrier (hB.trans hA.common) hA.apart (hc.trans hk) (by omega) ht A none
  refine ⟨packet A W F z none (R.neutral v),?_⟩
  intro x hv
  have eq := packet_base none hA.common heX hA.apart sdiff_subset hv
  have hz' := hz none x
  refine ⟨⟨(congrArg π eq).mp hz'.1,?_⟩,
    (congrArg (directedHamiltonian m) eq.symm).trans hz'.2⟩
  intro hx
  refine ⟨T,hT,fun _ hi => packet_guard none R hA hf hn heX hv hx hi,?_⟩
  intro i hi hi'
  obtain ⟨y,hy,hxy,hu⟩ := can_project hz x (eligible_sub _ hi) (R.enabled _ _ hi hi' hv)
  refine ⟨y,hy,fun j hj => (congrFun eq.symm j).trans (hxy j hj),?_⟩
  exact fun U hs he => hu U (fun _ h => R.enabled _ _ (hs h) (he _ h) hv)

end QGCT.Quantum.Residual.Tower
