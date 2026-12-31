module

public import QGCT.Quantum.CrestTrace

/-!
# Primary and secondary savings after activating a packet
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Frame

variable {n k P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)} {π : BitString n → Prop}
    {D : Frame C A π} {i : Fin n} {x y z : BitString n} {g h q u : Fin C.size}
    {p : Wire n C.size} {b : Bool} {Y : Finset (Fin C.size)} {S T : Finset (Fin n)} {e : ℕ}
    {U V : Finset (Fin C.size)} {t : Fin C.size}

open scoped Classical

variable {f f' : Fin C.size → Form (Wire n C.size)} {μ μ' ν ν' : Fin n → Fin C.size}
    {T' : Finset (Fin n)} {V' : Finset (Fin C.size)}

/-- A secondary gate admits a light form when the partner of the
primary marker passes through its neutral value. -/
def Promise (D : Frame C A π) (P : ℕ) (X : Finset (Fin n)) (z : BitString n)
    (b : Bool) (p : Wire n C.size) (u : Fin C.size) :=
  u ∈ D.mass ∧ ∃ f : Form (Wire n C.size), Light f ∧ f.deps ⊆ (D.form u).deps ∧
    ∃ R ⊆ A \ D.active, R.card ≤ 32*P ∧ ∃ Q ⊆ X, Q.card ≤ 6 ∧
      ∀ x, π x → Fixed x D.z R → Fixed x z Q → traceAt C x p = !b →
        f.eval (traceAt C x) = sig C u x

lemma Promise.expand (a : D.Promise P X z b p u) (hx : X ⊆ S) (hy : Fixed y z X) :
    D.Promise P S y b p u := by
  obtain ⟨hm,f,hf,hs,R,hR,hr,Q,hQ,hq,hv⟩ := a
  exact ⟨hm,f,hf,hs,R,hR,hr,Q,hQ.trans hx,hq,fun x px he h =>
    hv x px he (fun i hi => (h _ hi).trans (hy _ (hQ hi)))⟩

/-- A protected marker reading a retained label through a single positive
relay. The second site may coincide with the marker in a fifteen-site packet. -/
def Signal (D : Frame C A π) (k P : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) (z : BitString n) (f : Fin C.size → Form (Wire n C.size))
    (i : Fin n) (g u : Fin C.size) :=
  i ∈ D.active ∧ D.expense (.input i) ≤ k ∧ D.readers (.input i) ⊆ Y ∧
    ∃ h ∈ Y, f h = .pass (.lit (.input i) true) ∧ D.exits h = {g} ∧
      D.expense (.gate h) ≤ k ∧ h ≠ D.out ∧
      (∀ q ∈ Y, q ≠ h → Wire.input i ∉ (f q).deps) ∧
      ∃ b p, D.Pair g b (.gate h) p ∧ p ≠ .gate h ∧ (g = u ∨ D.Promise P X z b p u)

lemma Signal.expand (a : D.Signal k P X Y z f i g u) (hx : X ⊆ S) (hy : Y ⊆ U)
    (hz : Fixed y z X)
    (hs : ∀ q ∈ U, q ∈ D.live ∧ (f' q).deps ⊆ (D.form q).deps)
    (he : ∀ q ∈ Y, f' q = f q) :
    D.Signal k P S U y f' i g u := by
  obtain ⟨ha,hc,hr,h,hh,hf,hg,hq,ho,hn,b,p,hp,ne,he'⟩ := a
  refine ⟨ha,hc,hr.trans hy,h,hy hh,(he _ hh).trans hf,hg,hq,ho,?_,b,p,hp,ne,
    he'.imp_right (fun e => e.expand hx hz)⟩
  intro t hu ne h
  have hh := hr (mem_filter.mpr ⟨(hs _ hu).1,(hs _ hu).2 h⟩)
  rw [he _ hh] at h
  exact hn _ hh ne h

def cover (T : Finset (Fin n)) (μ ν : Fin n → Fin C.size) :=
  T.biUnion fun i => {μ i,ν i}

structure Dispatch (D : Frame C A π) (k P : ℕ) (X T : Finset (Fin n))
    (Y V : Finset (Fin C.size)) (z : BitString n)
    (f : Fin C.size → Form (Wire n C.size)) (μ ν : Fin n → Fin C.size) : Prop where
  active : X ⊆ D.active
  apart : Disjoint X T
  clear : Disjoint Y V
  charge : Y ⊆ D.mass
  paired : 4*T.card ≤ X.card ∧ X.card ≤ 6*T.card
  cost : Y.card + V.card = 4*X.card
  reserve : V = cover T μ ν
  edits : ∀ g ∈ Y, (f g).deps ⊆ (D.form g).deps ∧
    ∃ R Q, D.EditAt 6 P X Y ∅ Y z g R Q (f g)
  path : ∀ i ∈ T, D.Signal k P X Y z f i (μ i) (ν i)

end QGCT.Quantum.Residual.Frame
