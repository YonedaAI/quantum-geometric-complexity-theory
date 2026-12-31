module

public import QGCT.Gap.GuardXorPair

/-!
# Extra savings for an inversion killed by a mask setting

The standard two-reader argument counts only binary
losses. A nonconstant inverted wire made constant by a
restriction contributes a separate deleted NOT line.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.Guard

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

variable {f : Wire n} {g : Wire r} {e : Vertex ⊕ Fin r ≃ Fin n}
local notation "bcost" => Cslib.Circuits.Boolean.binaryCost

open QGCT.Gap.PairTests.Isolation.Promise

variable {T : Tests r} {U : Pool r} {t : Program signature n k}

namespace Toggle

open BooleanSemantics
open QGCT.Gap.PairTests.Isolation.Xor (orient)

variable {p : Program signature (r+1) k} {a : BitString r} {w : Wire (r+1)}
  {c : Bool} {x y : Wire r} {ρ : BitString r → BitString n}


theorem restrict (h : Minor ρ) (p : Program signature n k) :
    ∃ m, ∃ q : Program signature r m,
      (∀ x ∈ available interpretation p, Carry ρ q x) ∧
      m + (Xor.losses ρ p).card ≤ k ∧ q.cost bcost + (Xor.losses ρ p).card ≤ p.cost bcost ∧
      q.cost notCost ≤ p.cost notCost ∧
      (∀ w ∈ flipped p, Flat ρ w → ¬Static w → m + (Xor.losses ρ p).card < k) := by
  induction p with
  | empty =>
    refine ⟨0,.empty,?_,le_rfl,le_rfl,le_rfl,?_⟩
    · rintro _ ⟨w,rfl⟩
      cases w with
      | input i =>
        change Carry ρ _ (source i)
        intro hh
        obtain ⟨j,hj⟩ := (h i).resolve_left (hh.resolve_right (primary_varies i))
        exact ⟨.input j,hj.symm⟩
      | gate i => exact Fin.elim0 i
    intro x hx
    exact (Set.notMem_empty _ hx).elim
  | gate p l ih =>
    obtain ⟨m,q,hq,hb,hc,ht,hf⟩ := ih
    let v := fun i => p.wireFunction interpretation (l.wires i)
    have hr : (Xor.losses ρ (p.gate l)).card ≤ (Xor.losses ρ p).card + credit ρ l.op v :=
      Xor.losses_step ρ p l
    by_cases hh : l.op = .not ∧ Flat ρ (applyGate l.op v) ∧ ¬Static (applyGate l.op v)
    · have hz : credit ρ l.op v = 0 :=
        Nat.eq_zero_of_le_zero ((credit_binary _ _ _).trans (by rw [hh.1]; exact le_rfl))
      refine ⟨m,q,?_,by omega,by rw [Program.cost_gate]; omega,by rw [Program.cost_gate]; omega,
        fun _ _ _ _ => by omega⟩
      intro x hx
      rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hp
      · exact fun he => (he.elim (fun h => h hh.2.1) hh.2.2).elim
      exact hq x hp
    obtain ⟨j,w,hw,ha,hm,hc',ht'⟩ := carry_step q l.op v (fun i => hq _ ⟨l.wires i,rfl⟩)
    refine ⟨j,w,?_,by omega,by rw [Program.cost_gate]; omega,by rw [Program.cost_gate]; omega,?_⟩
    · intro x hx
      rcases Set.mem_insert_iff.mp (available_step p l hx) with rfl|hp
      · exact ha
      exact fun he => hw (hq _ hp he)
    intro u hu hl hn
    have hu' : u ∈ flipped p := by
      clear hr hm hc' ht' ha
      obtain ⟨o,w⟩ := l
      rw [flipped] at hu
      split at hu
      · next he =>
        subst o
        rcases Set.mem_insert_iff.mp hu with rfl|hu
        · exact (hh ⟨rfl,hl,hn⟩).elim
        exact hu
      exact hu
    have := hf _ hu' hl hn
    omega

def solved (g : Wire r) (U : Pool r) (p : Program signature (r+1) k) :=
  Xor.pending g U 1 ⊆ available interpretation p

def baseline (g : Wire r) (U : Pool r) := min (poolCost (insert g U))
  (poolCost (insert (Bool.not ∘ g) U))

theorem baseline_le (g : Wire r) (U : Pool r) (c : Bool) :
    baseline g U ≤ poolCost (insert (orient c g) U) := by
  cases c with
  | false => rw [Xor.orient_zero]; exact min_le_left _ _
  | true =>
    rw [show orient true g = Bool.not ∘ g by funext x; simp [orient]]
    exact min_le_right _ _

theorem projection (hg : ¬Static g) (hp : solved g U p) (c : Bool) :
    ∃ j, ∃ q : Program signature r j,
      insert (orient c g) U ⊆ available interpretation q ∧
      (∀ x ∈ available interpretation p, Carry (Xor.pin c) q x) ∧
      j + (Xor.losses (Xor.pin c) p).card ≤ k ∧
      q.cost bcost + (Xor.losses (Xor.pin c) p).card ≤ p.cost bcost ∧
      q.cost notCost ≤ p.cost notCost ∧
      (∀ w ∈ flipped p, Flat (Xor.pin c) w → ¬Static w →
        j + (Xor.losses (Xor.pin c) p).card < k) := by
  obtain ⟨j,q,hq,hc⟩ := restrict (Xor.pin_minor c) p
  have hv := hq _ (hp (Set.mem_insert _ _)) (Or.inl (Xor.output_live hg c))
  have he : maskParity g 1 ∘ Xor.pin c = orient c g := by funext x; simp [Xor.pin,orient,maskParity]
  rw [he] at hv
  exact ⟨j,q,Set.insert_subset hv (fun u hu => Xor.unpin
    (hq _ (hp (Set.mem_insert_of_mem _ ⟨u,hu,rfl⟩)))),hq,hc⟩

end Toggle

end QGCT.Gap.PairTests.Isolation.Guard
