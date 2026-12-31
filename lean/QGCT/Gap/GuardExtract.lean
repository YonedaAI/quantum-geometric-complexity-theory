module

public import QGCT.Gap.GuardRefund

/-!
# Common pinning for a separator and auxiliary wires

Varying old signals survive on the whole negative fiber.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate ExactOr
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

variable {Q : Program signature r m} {Q' : Program signature r k}
  {W : Finset (Wire r)} {d c : ℕ} {F : Bool → Bool → Bool}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost


variable {t : Program signature n k}

def Varies (Z : Set (BitString r)) (v : Wire r) : Prop :=
  ∃ s ∈ Z, ∃ t ∈ Z, v s ≠ v t

def fiber (e : Vertex ⊕ Fin r ≃ Fin n) (f : Wire n) : Set (BitString r) :=
  {s | ExactOr.outside e f s = false}

theorem extract_all (h₀ : ∃ a, ∀ p, f (install e p a) = seven p)
    (h₁ : ∀ p, seven p = false → ∃ s, f (install e p s) = true)
    (ht : f ∈ available interpretation t) :
    ∃ p, seven p = false ∧ ∃ j, ∃ Q : Program signature r j, ∃ u : Wire r,
      u ∈ available interpretation Q ∧ Covers e f (ExactOr.outside e f) p u ∧
      (∀ x ∈ available interpretation t, Varies (fiber e f) (x ∘ install e p) →
        ∃ y ∈ available interpretation Q, Set.EqOn y (x ∘ install e p) (fiber e f)) ∧
      j + 11 ≤ k ∧ Q.cost bcost + 11 ≤ t.cost bcost ∧ Q.cost notCost ≤ t.cost notCost := by
  obtain ⟨a,ha⟩ := h₀
  let f' := f ∘ shift (install e (ground 7) a)
  have he (p) (s) : f' (install e p s) = f (install e p (shift a s)) := by
    simp [f',shift_install]
  have hm : Sections e f' (ExactOr.outside e f') := by
    apply Sections.of_outside
    · intro p
      rw [he,show shift a (ground r) = a by funext i; simp [shift,ground]]
      exact ha p
    intro p hr
    obtain ⟨s,hs⟩ := h₁ p hr
    exact ⟨shift a s,by rw [he,shift_cancel,hs]⟩
  have hh : f' ∘ shift (install e (ground 7) a) ∈ available interpretation t := by
    rwa [show f' ∘ shift (install e (ground 7) a) = f by funext s; simp [f',shift_cancel]]
  obtain ⟨p,hr,j,Q,u,hQ,hc,hv,hb⟩ := shifted_all hm hh
  have hl (s) (hs : s ∈ fiber e f) : ExactOr.outside e f' (shift a s) = false := by
    apply outside_low.mpr
    intro q
    rw [he,shift_cancel,outside_low.mp hs q]
  refine ⟨p,hr,j,Q,u ∘ shift a,hQ,⟨fun s hs => hc.dark _ (hl s hs),?_⟩,?_,hb⟩
  · intro s hs
    apply hc.lit
    rw [he,shift_cancel,hs]
  rintro x hx ⟨s,hs,v,hv',hne⟩
  let x' := x ∘ shift (install e (ground 7) a)
  have hh' : x' ∘ shift (install e (ground 7) a) ∈ available interpretation t := by
    rwa [show x' ∘ shift (install e (ground 7) a) = x by funext s; simp [x',shift_cancel]]
  have hx' : (cofactor e (ExactOr.outside e f') hm.visible.starting p).Live x' := by
    intro h
    apply hne
    have hw := (h (shift a s) (hl s hs)).trans (h (shift a v) (hl v hv')).symm
    simpa [x',cofactor,shift_install,shift_cancel] using hw
  obtain ⟨y,hy,hy'⟩ := hv _ hh' hx'
  refine ⟨y,hy,?_⟩
  intro s hs
  simpa [x',shift_install,shift_cancel] using hy' (shift a s) (hl s hs)

end QGCT.Gap.PairTests.Isolation.Guard
