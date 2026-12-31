module

public import QGCT.Gap.FastIteration

/-!
# Separating each graph test into five products

The middle tag and the first private bit are allowed only at the
candidate vertex. The second private bits must all be zero. Products
over support bits are shared by the recursions from FastIteration.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fast

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Colors Colors.Model

variable {V : Type} {G : V → V → Prop} [Fintype V] (M : Model G V)

abbrev Wire (V : Type) [Fintype V] := BooleanFunction (arity V V)

def entries (i : V) : Wire V := fun x => x (idx (some (.inl i)))
def tag (v : V) : Wire V := fun x => x (idx (some (.inr (.inl v))))
def privateA (v : V) : Wire V := fun x => x (idx (some (.inr (.inr (.inl v)))))
def privateB (v : V) : Wire V := fun x => x (idx (some (.inr (.inr (.inr v)))))

def negated (y : V → Wire V) (i : V) : Wire V := fun x => !(y i x)

def contained (v : V) : Wire V := fun x => inside M entries v x && tag v x

def below (v : V) : Wire V := fun x =>
  !(Model.control x) && outside M (negated entries) v x &&
    except (negated tag) v x && except (negated privateA) v x && whole (negated privateB) x

theorem contained_iff (v : V) (x : BitString (arity V V)) :
    contained M v x = true ↔ M.block v false false ≤ x := by
  rw [Pi.le_def,idx.surjective.forall]
  simp only [contained,inside,Bool.and_eq_true,decide_eq_true_eq]
  simp [Option.forall,Sum.forall,atom,Bool.le_iff_imp,entries,tag]

theorem below_iff (v : V) (x : BitString (arity V V)) :
    below M v x = true ↔ x ≤ M.block v true false := by
  rw [Pi.le_def,idx.surjective.forall]
  simp only [below,outside,except,whole,all,Bool.and_eq_true,decide_eq_true_eq]
  have h (P : Prop) (b : Bool) : (¬ P → b = false) ↔ (b = true → P) := by cases b <;> simp
  simp [Option.forall,Sum.forall,atom,Bool.le_iff_imp,entries,tag,Model.control,negated,h,
    privateA,privateB,and_assoc]

end QGCT.Gap.Slices.Fast
