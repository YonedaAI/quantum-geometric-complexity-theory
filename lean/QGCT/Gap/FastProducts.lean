module

public import QGCT.Gap.FastOmissions

/-!
# The conjunctions inside and outside a support set

At one graph step all new products are old products with at most
two additional factors. Those factors are single input wires, full
products, or conjunctions omitting one index.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices.Fast

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

open Colors Colors.Myc

variable {V I : Type} {G : V → V → Prop} {n : ℕ}

def inside (M : Model G I) (y : I → BooleanFunction n) (v : V) : BooleanFunction n :=
  fun x => decide (∀ i ∈ M.support v, y i x = true)

def outside (M : Model G I) (y : I → BooleanFunction n) (v : V) : BooleanFunction n :=
  fun x => decide (∀ i ∉ M.support v, y i x = true)

def products (M : Model G I) (y : I → BooleanFunction n) : Pool n :=
  Set.range (inside M y) ∪ Set.range (outside M y)

def Linear [Fintype V] (M : Model G I) : Prop :=
  ∀ {n} (S : Pool n) (y : I → BooleanFunction n), (∀ i, y i ∈ S) →
    Synthesis interpretation S (products M y) (12*(Fintype.card V+1))

def earlier (y : Option (I ⊕ V) → BooleanFunction n) (i : I) := y (some (.inl i))
def middle (y : Option (I ⊕ V) → BooleanFunction n) (v : V) := y (some (.inr v))

variable [Nonempty V] (M : Model G I)
  (y : Option (I ⊕ V) → BooleanFunction n) (v : V)

theorem inside_old : inside (model M) y (old v) =
    fun x => inside M (earlier y) v x && middle y v x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq]
  simp [Option.forall,Sum.forall,model,support,old,earlier,middle]

theorem inside_shadow : inside (model M) y (shadow v) =
    fun x => y none x && inside M (earlier y) v x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq]
  simp [Option.forall,Sum.forall,model,support,shadow,earlier]

theorem inside_tip [Fintype V] : inside (model M) y none = whole (middle y) := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [inside,decide_eq_true_eq]
  simp [Option.forall,Sum.forall,model,support,whole,all,middle]

theorem outside_old [Fintype V] : outside (model M) y (old v) =
    fun x => y none x && outside M (earlier y) v x && except (middle y) v x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [outside,Bool.and_eq_true,decide_eq_true_eq]
  simp [Option.forall,Sum.forall,model,support,old,earlier,except,all,middle,and_assoc]

theorem outside_shadow [Fintype V] : outside (model M) y (shadow v) =
    fun x => outside M (earlier y) v x && whole (middle y) x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [outside,Bool.and_eq_true,decide_eq_true_eq]
  simp [Option.forall,Sum.forall,model,support,shadow,earlier,whole,all,middle]

theorem outside_tip [Fintype I] : outside (model M) y none =
    fun x => y none x && whole (earlier y) x := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [outside,Bool.and_eq_true,decide_eq_true_eq]
  simp [Option.forall,Sum.forall,model,support,whole,all,earlier]

end QGCT.Gap.Slices.Fast
