module

public import QGCT.Gap.PromiseRestrict

/-!
# Semantics and budget of a single partial XOR restriction

The mask bit is unconstrained and the exterior rows
are parametrized. A simultaneous collection of other
nonconstant old outputs is preserved on those rows.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Promise

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Xor
open BooleanSemantics

variable {ρ : BitString n → BitString n} {c b : Bool}
  {p : Program signature (n+1) k} {t u w : Tap (n+1)} {v : Wire (n+1)}

def liftRows (ρ : BitString n → BitString n) : BitString (n+1) → BitString (n+1) :=
  fun x => Xor.pin (x 0) (ρ (Fin.tail x))

def Has (ρ : BitString n → BitString n) (p : Program signature n k) (f : Wire n) :=
  ∃ v ∈ available interpretation p, ∀ x, v (ρ x) = f (ρ x)

theorem Has.mono {q : Program signature n k} {Q : Program signature n m}
    (h : Has ρ q f) (hs : available interpretation q ⊆ available interpretation Q) :
    Has ρ Q f := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hs hv,he⟩

theorem Has.pinAt {u : Wire (n+1)} (he : ∀ x, v (liftRows ρ x) = u (liftRows ρ x))
    (c : Bool) (s : BitString n) : v (pinAt ρ c s) = u (pinAt ρ c s) := by
  simpa [liftRows,Promise.pinAt,Xor.pin] using he (Xor.pin c s)

theorem Has.mask
    (he : ∀ x, v (liftRows ρ x) = orient c (balancedLift f) (liftRows ρ x))
    (b : Bool) (s : BitString n) :
    v (Promise.pinAt ρ b s) = orient (b ^^ c) f (ρ s) := by
  rw [Has.pinAt he]
  simp [orient,Promise.pinAt,Xor.pin,Bool.xor_left_comm]

theorem promised_toggle (hf : ¬Flat ρ f)
    (he : ∀ x, v (liftRows ρ x) = orient c (balancedLift f) (liftRows ρ x)) :
    Toggles ρ v := by
  constructor
  · intro x
    change v (pinAt ρ false x) ≠ v (pinAt ρ true x)
    rw [Has.mask he,Has.mask he]
    simp [orient]
  intro b hb
  apply hf
  intro x
  simpa [Has.mask he,orient] using hb x

theorem flat_tail : Flat (liftRows ρ) (f ∘ Fin.tail) ↔ Flat ρ f := by
  have hg : Fin.tail (ground (n+1)) = ground n := rfl
  constructor
  · intro h s
    simpa [liftRows,Xor.pin,hg] using h (Xor.pin false s)
  intro h s
  simpa [liftRows,Xor.pin,hg] using h (Fin.tail s)

theorem live_mask (hf : ¬Flat ρ f) : ¬ Flat (liftRows ρ) (balancedLift f) := by
  intro hh
  apply hf
  intro s
  have h := hh (Xor.pin false s)
  simpa [liftRows,Xor.pin,show Fin.tail (ground (n+1)) = ground n from rfl,ground] using h

theorem retain {Q : Program signature n m}
    (hs : ∀ v ∈ available interpretation p, Supply ρ (pinAt ρ b) Q v)
    (hf : ¬Flat ρ f) (hh : Has (liftRows ρ) p (f ∘ Fin.tail)) :
    Has ρ Q f := by
  obtain ⟨v,hv,he⟩ := hh
  have hu (s) : v (pinAt ρ b s) = f (ρ s) := by
    rw [Has.pinAt he]
    simp [pinAt,Xor.pin]
  have hn : ¬Flat (pinAt ρ b) v := fun h => hf (fun s =>
    (hu s).symm.trans ((h s).trans (hu (ground n))))
  obtain ⟨u,ha,hb⟩ := hs _ hv (Or.inl hn)
  exact ⟨u,ha,fun x => (congrFun hb x).trans (hu x)⟩

theorem choose_pin (hf : ¬Flat ρ f) (hp : Has (liftRows ρ) p (orient c (balancedLift f))) :
    ∃ d j, ∃ Q : Program signature n j,
      Has ρ Q (orient d f) ∧
      (∀ w, ¬Flat ρ w → Has (liftRows ρ) p (w ∘ Fin.tail) → Has ρ Q w) ∧
      j + 3 + d.toNat ≤ k ∧ Q.cost bcost + 3 + d.toNat ≤ p.cost bcost ∧
      Q.cost notCost ≤ p.cost notCost := by
  obtain ⟨v,hv,he⟩ := hp
  have hh := promised_toggle hf he
  obtain ⟨a,ha⟩ : ∃ a, 3 + (a ^^ c).toNat ≤ (Xor.losses (pinAt ρ a) p).card := by
    rcases hh.dichotomy hv c with h₀|h₁
    · exact ⟨c,by simpa using h₀⟩
    exact ⟨!c,by simpa using h₁⟩
  obtain ⟨j,Q,hQ,hk,hb,ht⟩ := restrict (pulls_pin ρ a) p
  obtain ⟨u,hu,hg⟩ := hQ _ hv (Or.inl (hh.live a))
  exact ⟨a ^^ c,j,Q,⟨u,hu,fun x => (congrFun hg x).trans (Has.mask he a x)⟩,
    fun _ => retain hQ,by omega,by omega,ht⟩

end QGCT.Gap.PairTests.Isolation.Promise
