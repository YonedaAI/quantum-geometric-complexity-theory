module

public import QGCT.Consistency.GateCloud

/-!
# The exact nonuniform analogue of the one-bit relay

Polynomial-size classical circuits followed by arbitrary polynomially
many coherent witness queries exist exactly when the full SAT tables
already have polynomial-size classical circuits. The hard direction
uses a restriction of one circuit at a near-linear length.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Master

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter

theorem transfer (hp : language f ∈ PPolyOn encBits)
    (h : ∀ᶠ m in atTop, Centered.excess Prefix.sat.language m ≤
      Centered.excess (language f) (span d m) + 3) :
    Prefix.sat.language ∈ PPolyOn encBits := by
  have h₁ := ((Centered.polynomial_catalog _).mp hp).comp (span_poly d)
  have h₂ : PolynomiallyBounded (fun _ => 3) := by fun_prop
  exact (Centered.polynomial_catalog _).mpr ((h₁.add h₂).mono h)

theorem elimination (hp : language f ∈ PPolyOn encBits) (ha : Relay.Assisted f d) :
    Prefix.sat.language ∈ PPolyOn encBits := transfer hp (gate_transfer ha)

theorem nonuniform : Prefix.sat.language ∈ PPolyOn encBits ↔
    ∃ f : Word → Bool, language f ∈ PPolyOn encBits ∧ ∃ d, Relay.Assisted f d := by
  constructor
  · intro hp
    let f (w : Word) := decide (w ∈ Prefix.sat.language)
    have he : ∀ x, x ∈ Prefix.sat.language ↔ f x = true := by simp [f]
    have hu : language f = Prefix.sat.language := Set.ext fun _ => (he _).symm
    refine ⟨f,by rwa [hu],0,?_⟩
    exact fun m b => ⟨Unit,inferInstance,Relay.emptyRun m b,Nat.zero_le _,Relay.zero_query he m b⟩
  rintro ⟨_,hp,_,ha⟩
  exact elimination hp ha

theorem obstruction : YonedaAI.StrongerGoal ↔
    ∀ f : Word → Bool, language f ∈ PPolyOn encBits → ∀ d, ¬Relay.Assisted f d := by
  rw [nonuniform_sat,nonuniform]
  simp

theorem witnesses (hg : YonedaAI.StrongerGoal) (hp : language f ∈ PPolyOn encBits)
    (d N : ℕ) :
    ∃ m ≥ N, ∃ q, 2^(count d m) ≤ 2*q ∧ Nonempty (Relay.Cloud f (span d m) q) := by
  by_contra he
  apply nonuniform_sat.mp hg
  apply transfer (d := d) hp
  filter_upwards [eventually_count d,eventually_ge_atTop N,eventually_ge_atTop 2] with m h hn hm
  exact (gate_or_cloud f hm (h.trans Nat.lt_two_pow_self.le)).resolve_right
    (fun hh => he ⟨m,hn,hh⟩)

theorem clouds (hg : YonedaAI.StrongerGoal) (hp : language f ∈ PPolyOn encBits)
    (a d N : ℕ) :
    ∃ n ≥ N, ∃ q > a*(n+1)^d, Nonempty (Relay.Cloud f n q) := by
  let k := d+a.size
  obtain ⟨u,hu⟩ := eventually_atTop.mp (eventually_count k)
  obtain ⟨m,hm,q,hq,hc⟩ := witnesses hg hp k (max N (max 1 u))
  have hn : m ≤ span k m := Nat.le_add_left _ _
  have h₂ : 2 ≤ span k m+1 := by omega
  have ha : a ≤ (span k m+1)^a.size := (Nat.size_le.mp le_rfl).le.trans
    (Nat.pow_le_pow_left h₂ _)
  have hl : a*(span k m+1)^d ≤ (span k m+1)^k := by
    refine (Nat.mul_le_mul_right _ ha).trans_eq ?_
    rw [← pow_add,Nat.add_comm a.size d]
  have hh := (margin (hu m (by omega))).trans_le hq
  have he : (span k m+1)^k ≤ ((span k m+1)^k)^2 :=
    Nat.le_self_pow (by decide) _
  exact ⟨_,by omega,q,by omega,hc⟩

theorem cloud_iff : YonedaAI.StrongerGoal ↔
    ∀ f : Word → Bool, language f ∈ PPolyOn encBits → ∀ a d N : ℕ,
      ∃ n ≥ N, ∃ q > a*(n+1)^d, Nonempty (Relay.Cloud f n q) := by
  constructor
  · exact fun hg _ hp => clouds hg hp
  intro h
  apply obstruction.mpr
  intro f hp d ha
  obtain ⟨_,_,_,hh,⟨C⟩⟩ := h f hp 36 (d*2) 0
  exact hh.not_ge (C.bound ha)


end Master

end Locks

end QGCT.Consistency
