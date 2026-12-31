module

public import QGCT.Gap.TwoRowSharp

/-!
# Weighted rises on the four-cube

Give weight three to each outer edge and two to each inner edge.
At most 36 units can rise at once. Self-duality cuts this to 30,
and monotone self-duality to 24. The proof uses only the star and
triangle possibilities for the three true pairs of a self-dual
labeling.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.FourCube

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

abbrev Vertex := BitString 4

structure Edge where
  lo : Vertex
  hi : Vertex
  lt : lo < hi

def Edge.rev (e : Edge) : Edge :=
  ⟨mirror e.hi,mirror e.lo,lt_of_le_of_ne (mirror_le e.lt.le)
    (fun h => e.lt.ne (by simpa using congrArg mirror h.symm))⟩

def O : Vertex := ![false,false,false,false]
def A : Vertex := ![true,false,false,false]
def B : Vertex := ![false,true,false,false]
def C : Vertex := ![false,false,true,false]
def D : Vertex := ![false,false,false,true]
def U : Vertex := ![true,true,false,false]
def V : Vertex := ![true,false,true,false]
def W : Vertex := ![true,false,false,true]

def edge (x y : Vertex) (h : (∀ i, x i ≤ y i) ∧ (∃ i, x i ≠ y i)) : Edge :=
  ⟨x,y,lt_of_le_of_ne h.1 (fun he => by obtain ⟨i,hi⟩ := h.2; exact hi (congrFun he i))⟩

def half (g : Edge → ℕ) :=
  3*(g (edge O A (by decide)) + g (edge O B (by decide)) + g (edge O C (by decide)) + g (edge O D (by decide))) +
  2*((g (edge A U (by decide)) + g (edge A V (by decide)) + g (edge A W (by decide))) +
     (g (edge B U (by decide)) + g (edge B (mirror W) (by decide)) + g (edge B (mirror V) (by decide))) +
     (g (edge C V (by decide)) + g (edge C (mirror W) (by decide)) + g (edge C (mirror U) (by decide))) +
     (g (edge D W (by decide)) + g (edge D (mirror V) (by decide)) + g (edge D (mirror U) (by decide))))

def weight (g : Edge → ℕ) := half g + half (fun e => g e.rev)

theorem half_mono : Monotone half := by
  intro f g h
  unfold half
  gcongr <;> apply h

theorem weight_mono : Monotone weight :=
  fun _ _ h => Nat.add_le_add (half_mono h) (half_mono fun e => h e.rev)

theorem half_add (f g : Edge → ℕ) : half (fun e => f e + g e) = half f + half g := by
  unfold half
  ring

theorem weight_add (f g : Edge → ℕ) : weight (fun e => f e + g e) = weight f + weight g := by
  unfold weight
  rw [half_add,half_add (fun e => f e.rev) (fun e => g e.rev)]
  omega

@[simp] theorem weight_zero : weight (fun _ => 0) = 0 := by rfl

@[simp] theorem weight_one : weight (fun _ => 1) = 72 := by rfl

def rise (a b : Bool) := (!a && b).toNat
def up (f : BooleanFunction 4) (e : Edge) := rise (f e.lo) (f e.hi)
def opposite (f : BooleanFunction 4) (x : Vertex) := !(f (mirror x))

theorem up_rev (f : BooleanFunction 4) (e : Edge) : up f e.rev = up (opposite f) e := by
  simp only [up,Edge.rev,opposite,rise,Bool.not_not,Bool.and_comm]

def fan (o a x y z : Bool) :=
  3*rise o a + 2*(rise a x+rise a y+rise a z)

def degree (x y z : Bool) := x.toNat + y.toNat + z.toNat

theorem half_fans (f : BooleanFunction 4) :
    half (up f) = fan (f O) (f A) (f U) (f V) (f W) +
      fan (f O) (f B) (f U) (f (mirror W)) (f (mirror V)) +
      fan (f O) (f C) (f V) (f (mirror W)) (f (mirror U)) +
      fan (f O) (f D) (f W) (f (mirror V)) (f (mirror U)) := by
  simp only [half,up,fan,edge]
  ring

theorem fan_bound : ∀ o a x y z : Bool, fan o a x y z ≤ 3+degree x y z := by decide

def middle (f : BooleanFunction 4) :=
  (f U).toNat + (f V).toNat + (f W).toNat +
  (f (mirror U)).toNat + (f (mirror V)).toNat + (f (mirror W)).toNat

theorem half_bound (f : BooleanFunction 4) : half (up f) ≤ 12+2*middle f := by
  rw [half_fans]
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (fan_bound _ _ _ _ _) (fan_bound _ _ _ _ _)) (fan_bound _ _ _ _ _)) (fan_bound _ _ _ _ _))
  unfold degree middle
  omega

theorem weight_bound (f : BooleanFunction 4) : weight (up f) ≤ 36 := by
  have hh : middle f + middle (opposite f) = 6 := by
    have h : ∀ x : Bool, x.toNat + (!x).toNat = 1 := by decide
    simp only [middle,opposite,mirror_mirror]
    have h₁ := h (f U)
    have h₂ := h (f V)
    have h₃ := h (f W)
    have h₄ := h (f (mirror U))
    have h₅ := h (f (mirror V))
    have h₆ := h (f (mirror W))
    omega
  simp only [weight,up_rev]
  change half (up f)+half (up (opposite f)) ≤ 36
  have h₁ := half_bound f
  have h₂ := half_bound (opposite f)
  omega

def fanMax (x y z : Bool) := max 3 (2*degree x y z)

theorem fan_le : ∀ o a x y z : Bool, fan o a x y z ≤ fanMax x y z := by decide

theorem fan_drop : ∀ o a x y z : Bool, fan o a x y z ≤
    2*degree x y z + fan (!o) (!a) (!x) (!y) (!z) := by decide

theorem fanMax_sum : ∀ x y z : Bool,
    fanMax x y z + fanMax x (!z) (!y) + fanMax y (!z) (!x) + fanMax z (!y) (!x) ≤ 15 :=
  by decide

theorem degree_sum : ∀ x y z : Bool,
    degree x y z + degree x (!z) (!y) + degree y (!z) (!x) + degree z (!y) (!x) = 6 :=
  by decide

theorem half_dual {f : BooleanFunction 4} (hf : SelfDual f) :
    half (up f) ≤ 15 ∧ half (up f) ≤ 12 + half (up fun x => !(f x)) := by
  unfold SelfDual at hf
  simp only [half_fans,hf]
  constructor
  · exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (fan_le _ _ _ _ _) (fan_le _ _ _ _ _)) (fan_le _ _ _ _ _)) (fan_le _ _ _ _ _)).trans
      (fanMax_sum _ _ _)
  apply le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (fan_drop _ _ _ _ _) (fan_drop _ _ _ _ _)) (fan_drop _ _ _ _ _)) (fan_drop _ _ _ _ _))
  have := degree_sum (f U) (f V) (f W)
  omega

theorem weight_dual {f : BooleanFunction 4} (hf : SelfDual f) :
    weight (up f) ≤ 30 ∧ weight (up f) ≤ 24 + weight (up fun x => !(f x)) := by
  have hm := half_dual hf
  unfold SelfDual at hf
  have he : opposite f = f := funext fun x => by simp [opposite,hf]
  have ht : opposite (fun x => !(f x)) = fun x => !(f x) := funext fun x => by simp [opposite,hf]
  simp only [weight,up_rev,he,ht]
  change half (up f) + half (up f) ≤ 30 ∧ _
  exact ⟨by omega,by
    change half (up f)+half (up f) ≤ 24+(half (up fun x => !(f x))+half (up fun x => !(f x)))
    omega⟩

end QGCT.Gap.Slices.FourCube
