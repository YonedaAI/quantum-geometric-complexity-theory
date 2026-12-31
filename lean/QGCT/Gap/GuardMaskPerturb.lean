module

public import QGCT.Gap.GuardMaskFibers

/-!
# Hiding a perturbation of an arbitrary resilient reference

The reference can be any Boolean function balanced on
the old named slices. The relabeling fixes the entire
new payload pointwise, even where the payload indicates
exactly which perturbation occurred.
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

namespace Scatter

open BooleanSemantics Slices
open Slices.Lift (front rear)

variable {h : Wire n} {u : Wire (n+r)} {d N : ℕ}



def baseTable (h : Wire n) (r : ℕ) : Wire (n+r) := h ∘ front
def changeTable (h : Wire n) (g : Wire r) : Wire (n+r) :=
  fun x => h (front x) ^^ !(g (rear x))

def move (e : Equiv.Perm (BitString n)) (g : Wire r) (x : BitString (n+r)) : BitString (n+r) :=
  if g (rear x) then x else Fin.append (e (front x)) (rear x)

theorem append_self (x : BitString (n+r)) : Fin.append (front (n:=n) (m:=r) x) (rear x) = x := by
  funext i
  cases i using Fin.addCases <;> simp [front,rear]

theorem move_rear (e : Equiv.Perm (BitString n)) (g : Wire r) (x : BitString (n+r)) :
    rear (move e g x) = rear (n:=n) (m:=r) x := by
  unfold move
  split <;> simp

theorem move_involutive {e : Equiv.Perm (BitString n)} (he : Function.Involutive e)
    (g : Wire r) : Function.Involutive (move e g) := by
  intro x
  by_cases hx : g (rear x) = true
  · simp [move,hx]
  rw [move,move_rear,ite_eq_right hx,move,ite_eq_right hx,Lift.front_append,
    he,append_self]

def oldNames (n r : ℕ) (T : Finset (Fin (n+r))) :=
  univ.filter (fun i : Fin n => i.castAdd r ∈ T)

theorem old_card (T : Finset (Fin (n+r))) : (oldNames n r T).card ≤ T.card := by
  rw [← card_image_of_injective _ (Fin.castAdd_injective n r)]
  apply card_le_card
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (mem_filter.mp hj).2

theorem lifted_slice {T : Finset (Fin (n+r))} (g : Wire r)
    (hh : BalancedOn (oldNames n r T) h) :
    ∃ e : Equiv.Perm (BitString (n+r)), Function.Involutive e ∧
      changeTable h g ∘ e = baseTable h r ∧
      BooleanSemantics.visible T ∘ e = BooleanSemantics.visible T ∧
      (rear (n:=n) (m:=r)) ∘ e = rear := by
  obtain ⟨u,hu,hc,hv⟩ := balanced_iff.mp hh
  refine ⟨Function.Involutive.toPerm _ (move_involutive hu g),move_involutive hu g,?_,?_,
    funext (move_rear u g)⟩
  · funext x
    change (h (front (move u g x)) ^^ !(g (rear (move u g x)))) = h (front (n:=n) (m:=r) x)
    rw [move_rear]
    by_cases hx : g (rear x) = true
    · simp [move,hx]
    have he : h (u (front x)) = !(h (front x)) := congrFun hc _
    simp [move,hx,he]
  funext x j
  change move u g x j.val = x j.val
  obtain ⟨i,hi⟩ := j
  cases i using Fin.addCases with
  | left i =>
    have hj : i ∈ oldNames n r T := mem_filter.mpr ⟨mem_univ _,hi⟩
    have he : u (front x) i = x (i.castAdd r) :=
      congrFun (congrFun hv (front x)) ⟨i,hj⟩
    unfold move
    split
    · rfl
    exact (Fin.append_left _ _ _).trans he
  | right i => exact congrFun (move_rear u g x) i

def Resilient (d : ℕ) (h : Wire n) := ∀ S : Finset (Fin n), S.card ≤ d → BalancedOn S h

theorem mask_resilient (h : Wire n) (d : ℕ) : Resilient d (maskParity h (d+1)) :=
  fun _ hs => maskParity_slice_balanced _ (Nat.lt_succ_of_le hs)

theorem profile (hh : Resilient d h) (g : Wire r) :
    Xor.Profiled d (changeTable h g) (baseTable h r) := by
  intro T ht
  obtain ⟨e,he,ha,hv,_⟩ := lifted_slice (T:=T) g (hh _ ((old_card _).trans ht))
  exact ⟨e,he,ha,hv⟩

end Scatter


end QGCT.Gap.PairTests.Isolation.Guard
