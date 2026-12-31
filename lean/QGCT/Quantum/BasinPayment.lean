module

public import QGCT.Quantum.BasinRows

/-!
# Admissible simultaneous savings at six prescribed entries

A payment charges three gates per assigned input plus one. Including
all readers of every assigned label makes the assignments compatible
as soon as payments have disjoint gate sets.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Surplus

namespace QGCT.Quantum.Basin

open QGCT.BooleanSemantics QGCT.Quantum.Switch

variable {m k t : ℕ} {C : Circuit signature (m*m) 1} {i j : Fin (m*m)}
  {g h r p q : Fin C.size} {P B : Finset (Fin C.size)}
  {A : Finset (Gain C (arcInputs m))}

open scoped Classical

open QGCT.Quantum.Frontier QGCT.Quantum.Ports QGCT.Quantum.Reclaim
open QGCT.Quantum.Pivotal (available)

open QGCT.Quantum.Promised (omitted Tags)
open QGCT.Quantum.Pivotal (crowded duplicate)

variable {w : Wire (m*m) C.size}
variable (f : Rigid A) (hm : 30 ≤ m)
  (hc : C.Computes interpretation (single (directedHamiltonian m)))


open QGCT.Quantum.Escape

open QGCT.Quantum.PinCut

open QGCT.Quantum.Tripod (inner)

variable {y z d s a b : Fin C.size} {l u : Fin (m*m)}
variable (ht : 2*(k+1)^t+2 < m)

open QGCT.Quantum.Tripod (Preset Redundant Bypass Further Pruned preset_input open_layer
  safe_layer Pointer distinct)

structure Payment (A : Finset (Gain C (arcInputs m))) (k t : ℕ) where
  root : Fin C.size
  labels : Finset (Fin (m*m))
  bits : BitString (m*m)
  gates : Finset (Fin C.size)
  dead : Finset (Fin C.size)
  bound : labels.card ≤ 6
  count : gates.card = 3*labels.card+1
  free : ∀ i ∈ labels, i ∉ used A
  seen : ∀ i ∈ labels, ∃ g, Reads C i g
  all : ∀ i ∈ labels, ∀ g, Reads C i g → g ∈ gates
  valid : ∀ g ∈ gates, OpenGate A g
  claimed : ∀ g ∈ gates, Claim A k t root g
  sub : dead ⊆ gates
  sealed : ∀ g ∈ dead, ∀ h, Feeds C g h →
    h ∈ gates ∧ ∃ b, Preset C bits labels (.gate h) b
  saved : ∀ g ∈ gates, g ∉ dead → Redundant C bits labels g

namespace Payment

variable (p : Payment A k t)

lemma small : p.gates.card ≤ 19 := by
  rw [p.count]
  have := p.bound
  omega

lemma disjoint {q : Payment A k t} (h : Disjoint p.gates q.gates) :
    Disjoint p.labels q.labels := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨g,e⟩ := p.seen i hi
  exact disjoint_left.mp h (p.all i hi g e) (q.all i hj g e)

end Payment

variable {S : Finset (Payment A k t)} {p₁ p₂ : Payment A k t}

open QGCT.Quantum.Localize (Assignment)

structure Batch (S : Finset (Payment A k t)) : Prop where
  disjoint : (↑S : Set (Payment A k t)).PairwiseDisjoint Payment.gates
  fresh : ∀ p ∈ S, Disjoint p.gates (extra A)
  active : ∀ p ∈ S, p.root ∈ terminals A k t

namespace Batch

def inputs (S : Finset (Payment A k t)) := S.biUnion Payment.labels
def outputs (S : Finset (Payment A k t)) := S.biUnion Payment.gates
def discard (S : Finset (Payment A k t)) := S.biUnion Payment.dead

lemma discard_sub : discard S ⊆ outputs S := by
  intro g hg
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp hg
  exact mem_biUnion.mpr ⟨p,hp,p.sub he⟩

variable (D : Batch S)

include D

lemma labels : (↑S : Set (Payment A k t)).PairwiseDisjoint Payment.labels :=
  fun p hp _ hq ne => p.disjoint (D.disjoint hp hq ne)

lemma count : (outputs S).card = 3*(inputs S).card+S.card := by
  unfold outputs inputs
  rw [card_biUnion D.disjoint,card_biUnion D.labels,mul_sum]
  simp only [Payment.count,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]

lemma agree (a : Pack A) (dummy : Fin (m*m)) :
    ∃ M : Assignment A, ∀ p ∈ S, Scope.Fixed M.z p.bits p.labels := by
  obtain ⟨M⟩ := Localize.assignment a dummy
  let z (i) := if h : ∃ p ∈ S, i ∈ p.labels then h.choose.bits i else M.z i
  have fixed (i) (hi : i ∈ used A) : z i = M.z i :=
    dite_eq_right fun h => h.choose.free _ h.choose_spec.2 hi
  have original (p) (hp : p ∈ A) : z p.i = p.b ∧ z p.j = p.b := by
    have hs := subset_biUnion_of_mem Gain.labels hp
    rw [fixed p.i (hs (by simp [Gain.labels])),fixed p.j (hs (by simp [Gain.labels]))]
    exact M.agree p hp
  refine ⟨⟨z,original,dummy⟩,?_⟩
  intro p hp i hi
  have e : ∃ q ∈ S, i ∈ q.labels := ⟨p,hp,hi⟩
  have he : e.choose = p := Classical.byContradiction fun ne =>
    disjoint_left.mp (D.labels e.choose_spec.1 hp ne) e.choose_spec.2 hi
  exact (dite_eq_left e).trans (congrArg (fun q => q.bits i) he)

lemma unique (ha : p₁ ∈ S) (hb : p₂ ∈ S) (ea : g ∈ p₁.gates) (eb : g ∈ p₂.gates) :
    p₁ = p₂ := Classical.byContradiction fun ne =>
      disjoint_left.mp (D.disjoint ha hb ne) ea eb

lemma gate_sets :
    ∃ Q : Fin C.size → Finset (Fin (m*m)), ∀ p ∈ S, ∀ g ∈ p.gates, Q g = p.labels := by
  refine ⟨fun g => if h : ∃ p ∈ S, g ∈ p.gates then h.choose.labels else ∅,?_⟩
  intro p hp g hg
  have e : ∃ q ∈ S, g ∈ q.gates := ⟨p,hp,hg⟩
  have he := D.unique e.choose_spec.1 hp e.choose_spec.2 hg
  exact (dite_eq_left e).trans (congrArg Payment.labels he)

theorem compile (a : Pack A) (dummy : Fin (m*m)) :
    ∃ M : Assignment A, Nonempty (Further M (inputs S) (outputs S) (discard S)) := by
  obtain ⟨M,hm⟩ := D.agree a dummy
  obtain ⟨Q,hQ⟩ := D.gate_sets
  have active (g) (hg : g ∈ outputs S) : OpenGate A g := by
    obtain ⟨p,hp,eg⟩ := mem_biUnion.mp hg
    exact p.valid _ eg
  refine ⟨M,⟨⟨Q,?_,?_,?_,fun g hg => (active g hg).binary,
    fun g hg => (active g (discard_sub hg)).out,discard_sub,?_,?_⟩⟩⟩
  · intro g hg
    obtain ⟨p,hp,eg⟩ := mem_biUnion.mp hg
    rw [hQ p hp g eg]
    exact subset_biUnion_of_mem _ hp
  · intro g hg
    obtain ⟨p,hp,eg⟩ := mem_biUnion.mp hg
    rw [hQ p hp g eg]
    exact p.bound
  · intro g hg he
    obtain ⟨p,hp,eg⟩ := mem_biUnion.mp hg
    exact disjoint_left.mp (D.fresh p hp) eg (mem_sdiff.mpr ⟨he,(p.valid _ eg).outside⟩)
  · intro g hg r er
    obtain ⟨p,hp,eg⟩ := mem_biUnion.mp hg
    have e := (p.sealed g eg r er).1
    exact ⟨mem_biUnion.mpr ⟨p,hp,e⟩,by rw [hQ p hp _ e,hQ p hp _ (p.sub eg)]⟩
  intro g hg hn
  obtain ⟨p,hp,eg⟩ := mem_biUnion.mp hg
  rw [hQ p hp _ eg]
  have he (x) (hx : Scope.Fixed x M.z p.labels) : Scope.Fixed x p.bits p.labels :=
    fun i hi => (hx _ hi).trans (hm p hp _ hi)
  by_cases hd : ∃ d ∈ discard S, Feeds C d g
  · obtain ⟨d,hd,ed⟩ := hd
    obtain ⟨q,hq,eq⟩ := mem_biUnion.mp hd
    obtain rfl := D.unique hp hq eg (q.sealed d eq g ed).1
    obtain ⟨b,hb⟩ := (p.sealed d eq g ed).2
    exact Or.inl ⟨b,fun x hx => hb _ (he x hx)⟩
  push Not at hd
  obtain ⟨w,hw,c,hc'⟩ := p.saved g eg (fun e => hn (mem_biUnion.mpr ⟨p,hp,e⟩))
  exact Redundant.bypass (p.valid g eg).binary ⟨w,hw,c,fun x hx => hc' _ (he x hx)⟩ hd

open QGCT.Quantum.Promised (depth)

theorem charge (a : Pack A) (ha : Pruned A)
    (hk : 0 < k) (hm : 12*depth k+30 ≤ m) (hm' : Localize.margin k ≤ m-1)
    (hc : C.Computes interpretation (single (directedHamiltonian m))) :
    3*k*(m*(m-1))+k*(A.card+(extra A).card+(leftovers A).card+S.card) ≤
      (k+55512)*C.size+196*(m*(m-1)) := by
  obtain ⟨M,⟨F⟩⟩ := D.compile a ⟨0,Nat.mul_pos (by omega) (by omega)⟩
  have := F.charge a ha hk hm hm' hc
  rw [D.count] at this
  linarith only [this]

end Batch


end QGCT.Quantum.Basin
