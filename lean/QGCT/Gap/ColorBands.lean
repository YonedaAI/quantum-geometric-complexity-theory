module

public import QGCT.Gap.ColorModel

/-!
# Three bands on a graph diagram

The bottom band is the downward closure of the third points of
the test paths. A true active wire there determines a unique
vertex. Its identity cannot change while the input increases
inside the band.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Colors

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {V I : Type} {G : V → V → Prop} [Fintype V] [Fintype I]

namespace Model

variable (M : Model G I) {u v : V} {x y : BitString (arity V I)}

def control (x : BitString (arity V I)) := x (idx none)

def small (x : BitString (arity V I)) : Prop := ∃ v, x ≤ M.block v true false

def event (A : Set V) (x : BitString (arity V I)) :=
  decide (∃ v ∈ A, M.block v false false ≤ x)

def rest (x : BitString (arity V I)) :=
  decide (∃ v : V, x (idx (some (.inr (.inr (.inl v))))) = true)

def band (x : BitString (arity V I)) :=
  if M.small x then 0 else if M.small (mirror x) then 2 else 1

def extend (f : BooleanFunction (arity V I)) (x : BitString (arity V I)) :=
  if M.small x then f x else if M.small (mirror x) then !(f (mirror x)) else control x

def side := M.extend (fun _ => true)
def dataWire := M.extend rest
def pivot := M.extend (M.event Set.univ)
def key (v : V) := M.extend (fun x => !(M.event {v} x))

def target (x : BitString (arity V I)) := med (M.side x) (M.dataWire x) (!(M.pivot x))

theorem small_control (h : M.small x) : control x = false := by
  obtain ⟨v,hv⟩ := h
  have hh := hv (idx none)
  simpa [control,atom,Bool.le_iff_imp] using hh

theorem small_disjoint (h : M.small x) : ¬M.small (mirror x) := by
  intro ht
  have hh : (!(control x)) = false := M.small_control ht
  rw [M.small_control h] at hh
  contradiction

theorem small_mono (h : x ≤ y) (hy : M.small y) : M.small x := by
  obtain ⟨v,hv⟩ := hy
  exact ⟨v,h.trans hv⟩

theorem band_mono : Monotone M.band := by
  intro x y h
  have hh := M.small_mono h
  have hl := M.small_mono (mirror_le h)
  unfold band
  split_ifs <;> first | omega | tauto

theorem event_mono (A : Set V) : Monotone (M.event A) := by
  intro x y h
  simp only [event,Bool.le_iff_imp,decide_eq_true_eq]
  exact fun ⟨v,hv,he⟩ => ⟨v,hv,he.trans h⟩

theorem rest_mono : Monotone (rest (V := V) (I := I)) := by
  intro x y h
  simp only [rest,Bool.le_iff_imp,decide_eq_true_eq]
  exact fun ⟨v,hv⟩ => ⟨v,Bool.le_iff_imp.mp (h _) hv⟩

theorem unique (h : x ≤ y) (hy : M.small y) (hu : M.block u false false ≤ x)
    (hv : M.block v false false ≤ y) : u = v := by
  obtain ⟨w,hw⟩ := hy
  exact (M.block_tag (hu.trans (h.trans hw))).trans (M.block_tag (hv.trans hw)).symm

theorem extend_dual (f : BooleanFunction (arity V I)) : SelfDual (M.extend f) := by
  intro x
  by_cases hx : M.small x
  · simp [extend,hx,M.small_disjoint hx]
  by_cases hy : M.small (mirror x)
  · simp [extend,hx,hy]
  simp only [extend,mirror_mirror,hx,hy,ite_false]
  rfl

theorem target_dual : SelfDual M.target := by
  intro x
  simp only [target,side,dataWire,pivot,M.extend_dual _ x,Bool.not_not]
  generalize M.extend (fun _ => true) x = a
  generalize M.extend rest x = b
  generalize M.extend (M.event Set.univ) x = c
  cases a <;> cases b <;> cases c <;> decide

theorem target_low (hx : M.small x) : M.target x = (rest x || !(M.event Set.univ x)) := by
  simp only [target,side,dataWire,pivot,extend,hx,ite_true]
  cases rest x <;> cases M.event Set.univ x <;> decide

theorem target_mid (hx : ¬M.small x) (hy : ¬M.small (mirror x)) : M.target x = control x := by
  simp only [target,side,dataWire,pivot,extend,hx,hy,ite_false]
  cases control x <;> decide

end Model

end QGCT.Gap.Slices.Colors
