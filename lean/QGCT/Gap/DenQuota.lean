module

public import QGCT.Gap.DenBounds

/-!
# Realizing integral allocations of sides

For every designated triangle divide the same demand among
its three sides. Their union is a multiset of pair helpers
with exactly the sum of the budgets.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Separate

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {A F G : Family n} {T : Triple n} {D : Pair n} {w : Triple n → ℕ}

variable {u : Pairs n} {x y z : Fin n} {ι : Type} [Fintype ι]

structure Quota where
  xy : ℕ
  xz : ℕ
  yz : ℕ

def Quota.total (q : Quota) := q.xy + q.xz + q.yz

def Serves (u : Pairs n) (P : Face n) (q : Quota) :=
  q.xy ≤ num u P.x P.y ∧ q.xz ≤ num u P.x P.z ∧ q.yz ≤ num u P.y P.z

theorem Serves.lower {P : Face n} {q : Quota} (h : Serves u P q) : q.total ≤ P.load u :=
  Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2

theorem num_mono (x y : Fin n) : Monotone (fun u : Pairs n => num u x y) := by
  intro u v he
  obtain ⟨s,rfl⟩ := Multiset.le_iff_exists_add.mp he
  change num u x y ≤ num (u+s) x y
  rw [num_add]
  exact Nat.le_add_right _ _

theorem Serves.mono {P : Face n} {q : Quota} {v : Pairs n}
    (h : Serves u P q) (he : u ≤ v) : Serves v P q :=
  ⟨h.1.trans (num_mono _ _ he),h.2.1.trans (num_mono _ _ he),h.2.2.trans (num_mono _ _ he)⟩

theorem supply (x y : Fin n) (h : x ≠ y) (d : ℕ) :
    ∃ u : Pairs n, u.card = d ∧ num u x y = d := by
  let D : Pair n := ⟨{x,y},card_pair h⟩
  refine ⟨d • {D},by simp,?_⟩
  have hh : num (d • ({D} : Pairs n)) x y = d * num {D} x y := Multiset.countP_nsmul _ _ _
  rw [hh,num_single,ite_eq_left (show D.val = {x,y} from rfl),mul_one]

theorem allocate (P : Face n) (q : Quota) :
    ∃ u : Pairs n, u.card = q.total ∧ Serves u P q := by
  obtain ⟨s,hs,h₁⟩ := supply _ _ P.xy q.xy
  obtain ⟨t,ht,h₂⟩ := supply _ _ P.xz q.xz
  obtain ⟨v,hv,h₃⟩ := supply _ _ P.yz q.yz
  refine ⟨s+t+v,by rw [Multiset.card_add,Multiset.card_add,hs,ht,hv]; rfl,?_⟩
  simp only [Serves,num_add,h₁,h₂,h₃]
  omega

theorem deliver (a : ι → Face n) (q : ι → Quota) (h : ∀ i, (q i).total = N) :
    ∃ u : Pairs n, u.card = N*Fintype.card ι ∧ ∀ i, Serves u (a i) (q i) := by
  choose v hv hs using fun i => allocate (a i) (q i)
  refine ⟨∑ i, v i,?_,fun i => (hs i).mono ?_⟩
  · rw [Multiset.card_sum]
    simp [hv,h,Nat.mul_comm]
  exact single_le_sum (fun i _ => Multiset.zero_le (v i)) (mem_univ i)

end QGCT.Gap.Cover.Separate
