module

public import QGCT.Quantum.SurplusShift

/-!
# Binary gates viewed from one of their sources
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

namespace QGCT.Quantum.Surplus

variable {n s : ℕ} {C : Circuit signature n 1} {g h : Fin C.size} {i : Fin n}
  {w u z : Wire n C.size} {b c : Bool}

def logic (b x y : Bool) := if b then x || y else x && y

@[simp] lemma logic_force (b y : Bool) : logic b b y = b := by cases b <;> simp [logic]
@[simp] lemma logic_force' (b y : Bool) : logic b y b = b := by cases b <;> simp [logic]
@[simp] lemma logic_pass (b y : Bool) : logic b (!b) y = y := by cases b <;> simp [logic]
@[simp] lemma logic_pass' (b y : Bool) : logic b y (!b) = y := by cases b <;> simp [logic]
@[simp] lemma logic_same (b y : Bool) : logic b y y = y := by cases b <;> simp [logic]
lemma logic_comm (b x y : Bool) : logic b x y = logic b y x := by
  cases b <;> simp [logic,Bool.and_comm,Bool.or_comm]

def join (b : Bool) (u w : Wire n s) : Line signature n s :=
  if b then ⟨Op.or,fun i => if i.val = 0 then u else w⟩
  else ⟨Op.and,fun i => if i.val = 0 then u else w⟩

lemma price_join (b : Bool) (u w : Wire n s) :
    price (join b u w) = 2 + (u.rank + w.rank) := by
  cases b <;>
    change 2 + (∑ i : Fin 2, (if i.val = 0 then u else w).rank) = _ <;>
    simp [Fin.sum_univ_two]

lemma read_join (b : Bool) (u w : Wire n s) (v : Wire n s → Bool) :
    read (join b u w) v = logic b (v u) (v w) := by cases b <;> rfl

lemma legal_join (b : Bool) (u w : Wire n s) (k : ℕ) (hu : u.rank ≤ k) (hw : w.rank ≤ k) :
    ∀ a, ((join b u w).wires a).rank ≤ k := by
  cases b <;> change ∀ i : Fin 2, (if i.val = 0 then u else w).rank ≤ k <;>
    intro i <;> split <;> assumption

abbrev bit (C : Circuit signature n 1) (g : Fin C.size) := Bridge.blocking (C.program.lines g).op

def Binary (C : Circuit signature n 1) (g : Fin C.size) :=
  2 ≤ signature.Arity (C.program.lines g).op

lemma Binary.pos (hb : Binary C g) : 0 < signature.Arity (C.program.lines g).op :=
  lt_of_lt_of_le (by decide) hb

lemma earlier (h : w ∈ args C g) : w.rank ≤ g.val := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  exact legal C g a

lemma before (ha : Wire.gate g ∈ args C h) : g < h := earlier ha

lemma other {v : Wire n C.size} (hu : u ∈ args C g) (hw : w ∈ args C g)
    (hne : u ≠ w) (hv : v ∈ args C g) : v = u ∨ v = w := by
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hw
  obtain ⟨c,_,rfl⟩ := mem_image.mp hv
  rcases Unbranched.exhaust_pair a b (fun e => hne (congrArg _ e)) c with rfl | rfl <;> simp

structure Pair (C : Circuit signature n 1) (g : Fin C.size) (u w : Wire n C.size) : Prop where
  left : u ∈ args C g
  right : w ∈ args C g
  binary : Binary C g
  price_eq : price (C.program.lines g) = 2 + (u.rank + w.rank)
  read_eq : ∀ v, read (C.program.lines g) v = logic (bit C g) (v u) (v w)
  args_eq : args C g = {u,w}

private lemma pair_line (L : Line signature n s) (hb : 2 ≤ signature.Arity L.op)
    (a : Fin (signature.Arity L.op)) :
    ∃ w ∈ univ.image L.wires, price L = 2 + ((L.wires a).rank + w.rank) ∧
      (∀ v, read L v = logic (Bridge.blocking L.op) (v (L.wires a)) (v w)) ∧
      univ.image L.wires = {L.wires a,w} := by
  rcases L with ⟨p,t⟩
  change Op at p
  cases p with
  | const z => contradiction
  | not => contradiction
  | and | or =>
    rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) a) with rfl | rfl
    · refine ⟨t 1,mem_image_of_mem _ (mem_univ 1),?_,fun v => rfl,?_⟩
      · simp [price,signature,Fin.sum_univ_two]
      ext y
      simp [signature,Fin.exists_fin_two]; grind
    refine ⟨t 0,mem_image_of_mem _ (mem_univ 0),?_,fun v => ?_,?_⟩
    · simp [price,signature,Fin.sum_univ_two];exact Nat.add_comm _ _
    · rw [logic_comm]; rfl
    ext y
    simp [signature,Fin.exists_fin_two]; grind

lemma Binary.pair (hb : Binary C g) (hu : u ∈ args C g) : ∃ w, Pair C g u w := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨w,hw,hp,he,hs⟩ := pair_line _ hb a
  exact ⟨w,mem_image_of_mem _ ha,hw,hb,hp,he,hs⟩

lemma Binary.both (hb : Binary C g) (hu : u ∈ args C g) (hw : w ∈ args C g)
    (hne : u ≠ w) : Pair C g u w := by
  obtain ⟨v,hv⟩ := hb.pair hu
  rw [hv.args_eq] at hw
  rcases mem_insert.mp hw with e | e
  · exact (hne e.symm).elim
  rw [mem_singleton.mp e]
  exact hv

lemma Pair.eval (h : Pair C g u w) (x : BitString n) : traceAt C x (.gate g) =
    logic (bit C g) (traceAt C x u) (traceAt C x w) := by rw [trace_gate,h.read_eq]

lemma Binary.force (hb : Binary C g) (hw : w ∈ args C g)
    (v : Wire n C.size → Bool) (h : v w = bit C g) :
    read (C.program.lines g) v = bit C g := by
  obtain ⟨_,ha⟩ := hb.pair hw
  rw [ha.read_eq,h,logic_force]

lemma Pair.no_shorter (h : Pair C g u w) (hn : Normal C) (hz : z.rank < w.rank)
    (he : ∀ x, traceAt C x (.gate g) = logic (bit C g) (traceAt C x u) (traceAt C x z)) :
    False := by
  have h' := hn.no_cheaper g (join (bit C g) u z)
    (legal_join _ _ _ _ (earlier h.left) (hz.le.trans (earlier h.right)))
    (by intro x;rw [read_join];exact he x)
  rw [h.price_eq,price_join] at h'
  omega

end QGCT.Quantum.Surplus
