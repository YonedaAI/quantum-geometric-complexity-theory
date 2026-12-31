module

public import QGCT.Quantum.GateWeights

/-!
# Two uses of a wire in a shared circuit

A wire carrying an essential variable cannot feed just two gates if
both gates read raw inputs and at least one of those inputs has a single
use. The two controlling settings can be imposed simultaneously.
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean

namespace QGCT.Quantum.Unbranched

variable {n : ℕ} {C : Circuit signature n 1} {E : Finset (Fin n)} {f : BooleanFunction n}

/-- Some slot at the consumer of p reads input i. We use this predicate
only when p itself is supplied by a gate. -/
def Direct (C : Circuit signature n 1) (p : C.Slot) (i : Fin n) : Prop :=
  ∃ b : C.Slot, p.1 = b.1 ∧ C.slotWire b = .input i

def Target (C : Circuit signature n 1) (p : C.Slot) : Prop :=
  ∃ i, Direct C p i ∧ uses C (.input i) = 1

lemma arity_le_two (op : Op) : signature.Arity op ≤ 2 := by cases op <;> decide +revert

lemma exhaust_pair {op : Op} (a b : Fin (signature.Arity op)) (hne : a ≠ b)
    (c : Fin (signature.Arity op)) : c = a ∨ c = b := by
  have h := arity_le_two op
  omega

lemma Direct.mask {p : C.Slot} {i : Fin n} {l : Fin C.size}
    (hd : Direct C p i) (hp : C.slotWire p = .gate l) :
    ∃ c, ∀ x y : BitString n, x i = c → y i = c →
      C.program.trace interpretation x (.gate p.1) =
      C.program.trace interpretation y (.gate p.1) := by
  rcases p with ⟨g, a⟩
  obtain ⟨⟨k, b⟩, h, hb⟩ := hd
  change g = k at h
  subst k
  change (C.program.lines g).wires b = .input i at hb
  have hne : a ≠ b := by
    rintro rfl
    change (C.program.lines g).wires a = .gate l at hp
    rw [hp] at hb
    contradiction
  obtain ⟨c, hc⟩ := controlling _ a b hne
  refine ⟨c, fun x y hx hy => ?_⟩
  change C.program.trace interpretation x (.gate g) = C.program.trace interpretation y (.gate g)
  rw [C.program.trace_gate, C.program.trace_gate]
  apply hc
  · rw [hb]; exact hx
  · rw [hb]; exact hy

lemma Direct.distinct_gates {p q : C.Slot} {i : Fin n} {l : Fin C.size}
    (hd : Direct C p i) (hp : C.slotWire p = .gate l) (hq : C.slotWire q = .gate l)
    (hne : p ≠ q) : p.1 ≠ q.1 := by
  rcases p with ⟨g, a⟩
  rcases q with ⟨k, b⟩
  obtain ⟨⟨m, c⟩, h, hc⟩ := hd
  change g = m at h
  subst m
  change g ≠ k
  rintro rfl
  have hab : a ≠ b := by intro he; subst b; contradiction
  rcases exhaust_pair a b hab c with rfl | rfl
  · rw [hp] at hc; contradiction
  · rw [hq] at hc; contradiction

lemma two_readers {w : Wire n C.size} {p q : C.Slot} (hp : C.slotWire p = w)
    (hq : C.slotWire q = w) (hne : p ≠ q) (h : uses C w = 2) :
    w ≠ C.outputs 0 ∧ (univ.filter fun p => C.slotWire p = w) = {p, q} := by
  have hs : {p, q} ⊆ univ.filter (fun p => C.slotWire p = w) := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · simp [hp]
    · rw [mem_singleton.mp ht]; simp [hq]
  have hd := card_le_card hs
  rw [uses, C.outDeg_eq_card_filter] at h
  rw [card_pair hne] at hd
  refine ⟨?_, (eq_of_subset_of_card_le hs ?_).symm⟩
  · intro he; rw [ite_eq_left he] at h; omega
  · rw [card_pair hne]; omega

/-- The value outside a region cannot change if all consumers of its
only exit stay fixed. -/
lemma unchanged_outside {x y : BitString n} {w : Wire n C.size}
    {i : Fin n} {U : Set (Wire n C.size)} (hu : .input i ∈ U)
    (hexit : ∀ p : C.Slot, C.slotWire p ∈ U → C.slotWire p = w ∨ Wire.gate p.1 ∈ U)
    (hxy : ∀ r, r ≠ i → x r = y r)
    (hguard : ∀ p : C.Slot, C.slotWire p = w →
      C.program.trace interpretation x (.gate p.1) =
      C.program.trace interpretation y (.gate p.1)) (u : Wire n C.size) (hou : u ∉ U) :
    C.program.trace interpretation x u = C.program.trace interpretation y u := by
  refine C.program.wire_induction
    (P := fun v => v ∉ U →
      C.program.trace interpretation x v = C.program.trace interpretation y v)
    (fun r h => hxy r (fun he => h (he.symm ▸ hu))) ?_ u hou
  intro l ih hl
  by_cases hd : ∃ a, (C.program.lines l).wires a = w
  · obtain ⟨a, ha⟩ := hd
    exact hguard ⟨l, a⟩ ha
  rw [C.program.trace_gate, C.program.trace_gate]
  apply congrArg
  funext z
  apply ih
  intro hz
  exact hd ⟨z, (hexit ⟨l, z⟩ hz).resolve_right hl⟩

theorem no_second_direct (hc : C.Computes interpretation (single f)) (hf : Resilient f E 2)
    {l : Fin C.size} (hcarry : Carries C E (.gate l)) (huse : uses C (.gate l) = 2)
    {p q : C.Slot} (hp : C.slotWire p = .gate l) (hq : C.slotWire q = .gate l)
    (hne : p ≠ q) (ht : Target C p) : ¬∃ j, Direct C q j := by
  obtain ⟨a, ha, hua⟩ := ht
  rintro ⟨b, hb⟩
  obtain ⟨hno, hread⟩ := two_readers hp hq hne huse
  obtain ⟨i, hi, U, hu, _, hr, ho, he⟩ := hcarry
  have diff {r : C.Slot} {j : Fin n} (hw : C.slotWire r = .gate l)
      (hd : Direct C r j) : i ≠ j := by
    rintro rfl
    obtain ⟨s, hs, hs'⟩ := hd
    have hu' : C.slotWire s ∈ U := hs'.symm ▸ hu
    rcases he s hu' with h | h
    · rw [hs'] at h; contradiction
    · rw [← hs] at h
      exact (C.rank_lt_of_slotWire_eq hw).not_ge (hr _ h)
  have hab : a ≠ b := by
    rintro rfl
    have hne' := ha.distinct_gates hp hq hne
    obtain ⟨p', hp', hp''⟩ := ha
    obtain ⟨q', hq', hq''⟩ := hb
    have heq := (one_use hp'' hua).2 q' hq''
    exact hne' (hp'.trans ((congrArg Sigma.fst heq.symm).trans hq'.symm))
  obtain ⟨c, hpc⟩ := ha.mask hp
  obtain ⟨d, hqd⟩ := hb.mask hq
  have hia := diff hp ha
  have hib := diff hq hb
  obtain ⟨x, y, hx, hxy, hne'⟩ := hf i hi {a, b} (by simp [hia, hib])
    (by rw [card_pair hab]) (fun j => if j = a then c else d)
  have hxa : x a = c := by simpa using hx a (by simp)
  have hxb : x b = d := by simpa [hab.symm] using hx b (by simp)
  have hout : C.outputs 0 ∉ U := fun h => hno (ho h).symm
  have heval : C.eval interpretation x 0 = C.eval interpretation y 0 := by
    refine unchanged_outside hu he hxy ?_ (C.outputs 0) hout
    intro s hs
    have hmem : s ∈ (univ.filter fun t => C.slotWire t = .gate l) := by simp [hs]
    rw [hread, mem_insert, mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hpc _ _ hxa ((hxy _ hia.symm).symm.trans hxa)
    · exact hqd _ _ hxb ((hxy _ hib.symm).symm.trans hxb)
  rw [hc, hc, single_apply, single_apply] at heval
  exact hne' heval

end QGCT.Quantum.Unbranched
