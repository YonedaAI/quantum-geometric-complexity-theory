module

public import QGCT.Quantum.BasinFan

/-!
# Using an internal gate in place of a repeated reader

Repeated mates are leaves with both raw operands assigned. Their
unique recipient lies strictly before the terminal by absorption.
This gives a distinct charge without any case split on tree shape.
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
  safe_layer Pointer distinct obstacles Points stubs obstacle_count)

namespace Fan

variable (D : Fan A k t y) {v v' v'' : ↥(users C y)}

def Repeated (v : ↥(users C y)) :=
  v.val ∉ rows A k t y ∧ ∃ u, v ≠ u ∧ D.mate v = D.mate u

lemma shared_leaf (e : D.Repeated v) : Leaf A k t y (D.mate v) := by
  obtain ⟨hn,u,ne,h⟩ := e
  rw [h]
  exact D.inner_mate (D.one_out ne hn)

lemma stem (h : Leaf A k t y (D.mate v)) : Stem A (D.label v) := by
  obtain ⟨i,hi,ei⟩ := mem_first.mp h.1
  refine ⟨(D.arm v).mem,(D.arm v).free,?_,v.val,D.mate v,D.ne v,D.raw v,D.reads v⟩
  intro r er
  refine ⟨(D.arm v).open1 er,?_⟩
  rcases (D.arm v).pair (D.reads v) (D.ne v) er with e|e
  · rw [e]
    exact (D.arm v).clear
  rw [e]
  exact (retained hi).safe.tail ei


/-- A second reader cannot enter the terminal itself. Otherwise its
opposite operation at the user violates two-step absorption. -/
lemma blocked_top (f : Rigid A) (h : Leaf A k t y (D.mate v))
    (e : Feeds C (D.mate v) y) : False :=
  blocked f.normal (D.mate_open v).binary (D.user_open v).binary
    (open_layer (in_layer (in_block D.mem))).binary (D.reads v) (D.raw v)
    (f.seed_different (D.stem h) (D.reads v) (D.raw v) (D.ne v).symm
      e (safe_layer f (in_layer (in_block D.mem)))) e (receives v)

def alt (v : ↥(users C y)) :=
  if h : D.Repeated v then (D.shared_leaf h).2.choose else D.mate v

lemma replacement (h : D.Repeated v) :
    D.alt v ∈ block A k t y ∧ Feeds C (D.mate v) (D.alt v) := by
  rw [alt,dite_eq_left h]
  exact (D.shared_leaf h).2.choose_spec

lemma mate_out (v) : D.mate v ∉ block A k t y := by
  intro h
  obtain ⟨a,_,b,_,_,_,hp⟩ := both D.mem h
  have e := D.reads v
  rw [Reads,hp.args_eq,mem_insert,mem_singleton] at e
  rcases e with e | e <;> contradiction

lemma alt_ne (f : Rigid A) (v) : D.alt v ≠ y := by
  intro e
  by_cases h : D.Repeated v
  · have e' := (D.replacement h).2
    rw [e] at e'
    exact D.blocked_top f (D.shared_leaf h) e'
  rw [alt,dite_eq_right h] at e
  exact D.mate_out v (e.symm ▸ in_block D.mem)

lemma alt_user (v) : D.alt v ∉ users C y := by
  by_cases h : D.Repeated v
  · exact fun e => (before (mem_users.mp e)).not_ge (latest D.mem (D.replacement h).1)
  rw [alt,dite_eq_right h]
  exact D.not_user v

lemma alt_succ (h : D.Clear) (v v') : D.alt v ≠ D.succ v' := by
  by_cases e : D.Repeated v
  · exact (lt_of_le_of_lt (latest D.mem (D.replacement e).1) (D.later v')).ne
  rw [alt,dite_eq_right e]
  exact h v v'

lemma alt_open (v) : OpenGate A (D.alt v) := by
  by_cases e : D.Repeated v
  · exact open_layer (in_layer (D.replacement e).1)
  rw [alt,dite_eq_right e]
  exact D.mate_open v

lemma alt_claim (v) : Claim A k t y (D.alt v) := by
  by_cases e : D.Repeated v
  · exact Or.inl (Or.inl (D.replacement e).1)
  rw [alt,dite_eq_right e]
  exact Or.inr ⟨.input (D.label v),D.reads v,D.reads v,v.val,D.ne v,D.arm v,receives v⟩

lemma succ_claim (v) : Claim A k t y (D.succ v) :=
  Or.inr ⟨.gate v.val,D.sends v,Or.inr ⟨reserved_user D.mem (receives v),receives v⟩⟩

lemma mate_present (v) : D.mate v ∈ univ.image D.alt := by
  by_cases h : D.Repeated v
  · obtain ⟨nh,r,ne,e⟩ := h
    have nr : ¬ D.Repeated r := fun d => d.1 (D.one_out ne nh)
    exact mem_image.mpr ⟨r,mem_univ _,(dite_eq_right nr).trans e.symm⟩
  exact mem_image.mpr ⟨v,mem_univ _,dite_eq_right h⟩

lemma alt_inj (f : Rigid A) : Function.Injective D.alt := by
  intro v w e
  by_contra ne
  by_cases a : D.Repeated v
  · by_cases b : D.Repeated w
    · exact b.1 (D.one_out ne a.1)
    rw [show D.alt w = D.mate w from dite_eq_right b] at e
    exact D.mate_out w (e ▸ (D.replacement a).1)
  by_cases b : D.Repeated w
  · rw [show D.alt v = D.mate v from dite_eq_right a] at e
    exact D.mate_out v (e.symm ▸ (D.replacement b).1)
  rw [alt,dite_eq_right a,alt,dite_eq_right b] at e
  have hv : v.val ∈ rows A k t y := Classical.byContradiction fun h => a ⟨h,w,ne,e⟩
  have hw : w.val ∈ rows A k t y := Classical.byContradiction fun h => b ⟨h,v,Ne.symm ne,e.symm⟩
  exact ne (D.same_mate e hv hw f)

end Fan

end QGCT.Quantum.Basin
