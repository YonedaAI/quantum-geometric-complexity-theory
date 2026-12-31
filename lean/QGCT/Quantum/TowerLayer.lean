module

public import QGCT.Quantum.TowerGuard

/-!
# A promise supporting another simultaneous set of unique readers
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

/-- The late variation and the final flip both stay in the preceding
promise. Each new group of flags has its own portion of the diagonal. -/
def Added (π : BitString (m*m) → Prop) (B : Finset (Fin m))
    (R : Marks F l) (L : Finset (Fin (m*m)))
    (M : Fin (m*m) → Finset (Fin (m*m))) (v x : BitString (m*m)) :=
  π x ∧ (Fixed x v (internal B \ loops F) →
    ∃ T ⊆ L, (∀ j ∈ T, Fixed x v (M j)) ∧
      ∀ i ∈ eligible B, Fixed x v (R.flags i) →
        ∃ y u, π y ∧ π u ∧ Varies x y T ∧ Varies y u {i} ∧
          directedHamiltonian m y ≠ directedHamiltonian m u)

def agenda (X E : Finset (Fin m)) (p : Fin m) (r : Fin m → Prop) :
    modes X → BitString (m*m) → Bool
  | none => result E p r
  | some t => fun x => x t.1

lemma select_mode (hh : E ⊆ X) (hp : p ∈ E)
    (hs : X ⊆ D) (hm : 2*(X.card+12) ≤ D.card)
    (r : Fin m → Prop) (s : modes X) : Menu D X (agenda X E p r s) := by
  cases s with
  | none => exact restore_menu hp hh hs hm r
  | some t =>
    obtain ⟨i,hi⟩ := t
    obtain ⟨ha,hx⟩ := mem_inter.mp hi
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp ha
    obtain ⟨ha,hb⟩ := internal_iff.mp hx
    exact Menu.single hs ha hb (mem_activeArcs.mp hab).1 hm

variable {r : Fin m → Prop} {A : Device D X q ∅ S (agenda X E p r)}

lemma can_flip (h : carries A π W F z) (x : BitString (m*m))
    (hi : i ∈ arcInputs m) (he : i ∈ internal X) :
    ∃ y u, π y ∧ π u ∧ Varies (packet A W F z none x) y S ∧ Varies y u {i} ∧
      directedHamiltonian m y ≠ directedHamiltonian m u := by
  let s : modes X := some ⟨i,mem_inter.mpr ⟨hi,he⟩⟩
  let u := Function.update x i (!(x i))
  refine ⟨_,_,(h s x).1,(h s u).1,switch_packet _ _,?_,?_⟩
  · intro j hj
    exact input_packet _ (Function.update_of_ne (notMem_singleton.mp hj) _ _).symm
  rw [(h _ _).2,(h _ _).2]
  change x i ≠ u i
  simp [u]

def spread (d l t : ℕ) := d+(d+t)*l

/-- Install a new address layer whose default mode returns to the old
subproblem. Earlier promises hold in every mode of this layer. -/
theorem Lift.extend (h : Lift π B F k) (R : Marks F l)
    (hB : B ⊆ H) (hH : H.card ≤ t)
    (hs : ∀ i ∈ L, (vertices (M i)).card ≤ t) (hn : ∀ i ∈ L, i ∉ M i)
    (hf : ∀ i ∈ L, Disjoint (M i) (loops F))
    (ho : Offers L (fun i => vertices (M i)) H (size (spread d l t) t))
    (hk : size (spread d l t) t ≤ k) (hm : k+k ≤ m) (v : BitString (m*m)) :
    Lift (Added π H R L M v) H (F \ R.pool) d := by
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
  obtain ⟨y,u,hy,hu,hxy,hyu,he⟩ := can_flip hz x (eligible_sub _ hi) (R.enabled _ _ hi hi' hv)
  exact ⟨y,u,hy,hu,fun j hj => (congrFun eq.symm j).trans (hxy j hj),hyu,he⟩

end QGCT.Quantum.Residual.Tower
