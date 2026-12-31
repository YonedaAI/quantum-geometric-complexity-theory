module

public import QGCT.Quantum.TowerStock

/-!
# Paying for local transmissions without losing the next projection test
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual.Tower

open QGCT.BooleanSemantics QGCT.Quantum.Switch QGCT.Quantum.Bridge
open QGCT.Quantum.Shield QGCT.Quantum.Beacon QGCT.Quantum.Residual.Frame

variable {m k t d K l : ℕ} {C : Circuit signature (m*m) 1}
    {i : Fin (m*m)} {L S T X : Finset (Fin (m*m))} {g h : Fin C.size}
    {H B F : Finset (Fin m)}
    {π : BitString (m*m) → Prop} {f : Fin (m*m) → Fin C.size}
    {Y : Finset (Fin C.size)}

open scoped Classical

variable {D : Frame C (allowed F) π} {r q J p : ℕ}

/-- Uniform invariants before an entire edit-and-transmission round. -/
structure Available (D : Frame C (allowed F) π) (B : Finset (Fin m)) (l r K d : ℕ) : Prop where
  lift : Lift π B F d
  stock : r * Tower.stock m l ≤ F.card
  points : B.card ≤ K
  active : D.active ⊆ eligible B
  standard : D.standard
  aligned : D.aligned
  bound : D.Bound K
  bounded : D.bounded K
  pos : 2 ≤ K

def budget (q K t : ℕ) := K+allowanceFor q K t+t

def poolSize (d l t m : ℕ) := count (size (spread d l t) t) t * m + 1

private lemma count_mono (k : ℕ) (hk : 1 ≤ k) : Monotone (count k) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [count]
  exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_add_left _ _)

lemma Offers.weaken {U : Fin (m*m) → Finset (Fin m)}
    (h : Residual.Offers L U H k) (B : Finset (Fin m)) : Residual.Offers L U (B ∪ H) k := by
  intro D hd
  obtain ⟨u,w,hu,hw,hn,he,hf⟩ := h D hd
  exact ⟨u,w,hu,hw,hn,he,fun _ h hh => mem_union_right _ (hf _ h hh)⟩

/-- Remove transmissions and bound the number of labels lost to
the reserve, allowing a new projection test to be used next. -/
theorem renew_routes {ρ : ℕ}
    (a : Available D B l (r+1) K J) (hf : D.Routes q f S)
    (hmult : ∀ U ⊆ S, U.card ≤ ρ*(U.image f).card)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hj : J+J ≤ m)
    (ht : K + 2*pathBudget q K ≤ t)
    (hd : d ≤ J) (hs : size (spread d l t) t ≤ J) :
    ∃ F' B' π', ∃ G : Frame C (allowed F') π',
      Available G B' l r (budget q K t) d ∧
      G.mass.card ≤ D.mass.card ∧
      D.active.card ≤ G.active.card + 2*t*m ∧
      ρ*G.mass.card + S.card ≤
        ρ*D.mass.card + 2*t*m + 4*poolSize d l t m := by
  have hk : K ≤ budget q K t := by unfold budget;omega
  let N := poolSize d l t m
  by_cases he : S.card ≤ 4*N
  · have h₁ := a.stock
    rw [Nat.succ_mul] at h₁
    refine ⟨F,B,π,D,⟨fun E h => a.lift _ (h.trans hd),by omega,a.points.trans hk,a.active,
      a.standard,a.aligned,fun g => (a.bound g).trans hk,
      fun g => (a.bounded g).trans hk,a.pos.trans hk⟩,le_rfl,Nat.le_add_right _ _,?_⟩
    change ρ*_+S.card ≤ _+4*N
    omega
  obtain ⟨T,L,hT,hL,hN,hsize,hh⟩ := hf.divide N (by omega)
  have h₁ : D.Routes q f T := fun _ h => hf _ (hT h)
  have h₂ : D.Routes q f L := fun _ h => hf _ (hL h)
  have h₃ : L ⊆ arcInputs m := (h₂.sub.trans a.active).trans (eligible_sub _)
  have h₄ (i) (hi : i ∈ L) : (vertices (D.pathLocks i)).card ≤ 2*pathBudget q K :=
    (vertices_card _).trans (Nat.mul_le_mul_left _ ((h₂ _ hi).some.fee a.bound))
  have h₅ : count (size (spread d l t) t) (2*pathBudget q K)*m < L.card := by
    have hpos : 1 ≤ size (spread d l t) t := by unfold size width;omega
    exact lt_of_le_of_lt (Nat.mul_le_mul_right m (count_mono _ hpos (by omega)))
      (show count (size (spread d l t) t) t*m < L.card from hN)
  obtain ⟨Z,hZ,ho⟩ := supply h₃ h₄ h₅
  let H := B ∪ Z
  have hH : H.card ≤ t := (card_union_le _ _).trans
    ((Nat.add_le_add a.points hZ).trans ht)
  obtain ⟨R,hR⟩ := Marks.choose hl a.stock
  have hv : Lift (Added π H R L D.pathLocks D.z) H (F \ R.pool) d :=
    a.lift.extend R subset_union_left hH (fun _ e => (h₄ _ e).trans (by omega))
      (fun _ h e => disjoint_left.mp (D.path_free _) e (h₂.sub h))
      (fun _ _ => disjoint_left.mpr fun _ h => mem_compl.mp (path_allowed a.aligned _ h))
      (Offers.weaken ho B) hs hj _
  obtain ⟨G,hg,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := upgrade_weighted (ρ:=ρ)
    (fun U hu => hmult U (hu.trans hT)) R hH hm hc a.standard a.aligned a.bound
    a.bounded (a.active.trans (eligible_sub _)) h₂ h₁ hh
  have hu : allowanceFor q K t ≤ budget q K t := by unfold budget;omega
  refine ⟨_,H,_,G,⟨hv,hR,hH.trans (by unfold budget;omega),hg,h₁,h₂,fun g =>
    (h₃ g).trans hu,fun g => (h₄ g).trans hu,a.pos.trans hk⟩,h₅,h₆,?_⟩
  change ρ*_+S.card ≤ _+4*N
  omega

/-- At most four direct or inverted singleton labels can use any marker. -/
theorem renew
    (a : Available D B l (r+1) K J) (hr : D.Regular q p X Y)
    (hc : C.Computes interpretation (single (directedHamiltonian m)))
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hj : J+J ≤ m)
    (ht : K + 2*pathBudget q K ≤ t)
    (hd : d ≤ J) (hs : size (spread d l t) t ≤ J) :
    ∃ F' B' π', ∃ G : Frame C (allowed F') π',
      Available G B' l r (budget q K t) d ∧
      G.mass.card ≤ D.mass.card ∧
      D.active.card ≤ G.active.card + 2*t*m ∧
      4*G.mass.card + (D.readyLabels q X Y).card ≤
        4*D.mass.card + 2*t*m + 4*poolSize d l t m := by
  let S := D.readyLabels q X Y
  let _ : Nonempty (Fin C.size) := ⟨D.out⟩
  choose! f h using (show ∀ i ∈ S, ∃ g, Nonempty (D.Port q i g) from fun _ hi => hr.port hi)
  have hf : D.Routes q f S := h
  apply renew_routes a hf _ hc hl hm hj ht hd hs
  intro U hU
  have hu : D.Routes q f U := fun _ h => hf _ (hU h)
  exact hu.price

end QGCT.Quantum.Residual.Tower
