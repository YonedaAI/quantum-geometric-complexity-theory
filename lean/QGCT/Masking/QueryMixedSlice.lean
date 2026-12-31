module

public import QGCT.Masking.QueryCyclePlace
public import QGCT.Masking.NoisePadding

/-!
# A localized interpolation family for simultaneous precisions

A low-order interpolation test is active on one slice. The common
background ignores the coefficient block, so matching translations
still agree after the background is added. The payload also ignores
the coefficient block. Both observations are needed at higher orders.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Cslib.Circuits QGCT.Moments
open Cslib.Circuits.Boolean (interpretation)
open scoped Classical

namespace Coherent.Mixed

variable {p m r k d : ℕ}

def project (p m r : ℕ) (x : BitString (p+m+r)) : BitString (m+r) :=
  Fin.append (back p m (front (p+m) r x)) (back (p+m) r x)

def split (p m r : ℕ) : BitString p × BitString (m+r) ≃ BitString (p+m+r) where
  toFun a := Fin.append (Fin.append a.1 (front m r a.2)) (back m r a.2)
  invFun x := (front p m (front (p+m) r x),project p m r x)
  left_inv a := by simp [project,append_front_back]
  right_inv x := by simp [project,append_front_back]

theorem project_split (x : BitString p × BitString (m+r)) :
    project p m r (split p m r x) = x.2 :=
  congrArg Prod.snd ((split p m r).symm_apply_apply x)

theorem project_shift (a x : BitString (p+m+r)) :
    project p m r (shift a x) = shift (project p m r a) (project p m r x) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp only [project,shift,Fin.append_left]; rfl
  | right i => simp only [project,shift,Fin.append_right]; rfl

theorem project_cost (p : ℕ) (u : BooleanFunction (m+r)) :
    size (u ∘ project p m r) ≤ size u := by
  let pick : Fin (m+r) → Fin (p+m+r) :=
    Fin.append (fun i => Fin.castAdd r (Fin.natAdd p i)) (fun i => Fin.natAdd (p+m) i)
  have hh : u ∘ project p m r = fun x => u (x ∘ pick) := by
    funext x
    apply congrArg u
    funext i
    cases i using Fin.addCases with
    | left i => simp only [Function.comp_apply,pick,project,Fin.append_left]; rfl
    | right i => simp only [Function.comp_apply,pick,project,Fin.append_right]; rfl
  rw [hh]
  exact complexity_select u pick

theorem slice_cost (u : BooleanFunction p) (r : ℕ) :
    size (Noise.fixed r u) ≤ size u + (r*2+1)+1 := by
  let v : BooleanFunction (p+r) := fun x => decide (back p r x = origin r)
  let neg (i : Fin r) : BooleanFunction (p+r) := fun x => !(back p r x i)
  have hh (i : Fin r) : Synthesis interpretation (inputs (p+r)) {neg i} 1 :=
    (Synthesis.of_mem (show (fun x : BitString (p+r) => back p r x i) ∈
      inputs (p+r) from ⟨Fin.natAdd p i,rfl⟩)).not
  have hv : size v ≤ r*2+1 := by
    have ht := Synthesis.forall_mem univ neg (fun _ => 1) (fun i _ => hh i)
    simpa [size,v,neg,origin,funext_iff] using ht.complexity_le
  exact (Boolean.complexity_and_le (pad r u) v).trans
    (Nat.add_le_add_right (Nat.add_le_add (complexity_pad r u) hv) _)

variable [NeZero m]

def splice (k : ℕ) (u : BooleanFunction (m+r)) (f : BooleanFunction m) :
    BooleanFunction (k*m+m+r) :=
  Noise.combine (u ∘ project (k*m) m r) (Noise.fixed r (table m k f))

theorem splice_cost (k : ℕ) (u : BooleanFunction (m+r)) :
    size (splice k u (fun _ => false)) ≤ size u + (evalCost m k + (r*2+1)+1)+4 := by
  apply (Boolean.complexity_xor_le _ _).trans
  apply Nat.add_le_add_right
  apply Nat.add_le_add (project_cost _ _)
  exact (slice_cost ..).trans (Nat.add_le_add_right (Nat.add_le_add_right (table_easy k) _) _)

theorem splice_injective (k : ℕ) (u : BooleanFunction (m+r)) :
    Function.Injective (splice (m := m) k u) := by
  intro f g h
  apply table_injective k
  funext x
  simpa [splice,Noise.combine,Noise.fixed] using
    congrFun h (Fin.append x (origin r))

theorem splice_sample (k : ℕ) (u : BooleanFunction (m+r)) (f g : BooleanFunction m) :
    SampleAgreement (splice k u f) (splice k u g) k := by
  intro d hd xs
  obtain ⟨e,hi,hb,he⟩ := exists_sample_match (wordBasis m) 0 f g hd
    (front (k*m+m) r ∘ xs)
  let T (a : BitString (k*m+m+r)) := Fin.append (e (front (k*m+m) r a)) (back (k*m+m) r a)
  have ht : Function.Involutive T := by
    intro a
    simp only [T,front_append,back_append]
    rw [hi,append_front_back]
  have hp (a) : project (k*m) m r (T a) = project (k*m) m r a := by
    simp only [project,T,front_append,back_append]
    exact congrArg (fun y => Fin.append y (back (k*m+m) r a)) (hb (front (k*m+m) r a))
  refine ⟨ht.toPerm _,ht,fun a i => ?_⟩
  have hx : front (k*m+m) r (shift (T a) (xs i)) =
      shift (e (front (k*m+m) r a)) (front (k*m+m) r (xs i)) := by
    change shift (front (k*m+m) r (T a)) _ = _
    rw [show front (k*m+m) r (T a) = e (front (k*m+m) r a) from front_append _ _]
    rfl
  have hy : back (k*m+m) r (shift (T a) (xs i)) = back (k*m+m) r (shift a (xs i)) := by
    change shift (back (k*m+m) r (T a)) _ = _
    rw [show back (k*m+m) r (T a) = back (k*m+m) r a from back_append _ _]
    rfl
  change _ = splice k u g (shift (T a) (xs i))
  simp only [splice,Noise.combine,Function.comp_apply,project_shift,hp,Noise.fixed,hx,hy]
  rw [show table m k f (front (k*m+m) r (shift a (xs i))) =
    table m k g (shift (e (front (k*m+m) r a)) (front (k*m+m) r (xs i))) from
    he (front (k*m+m) r a) i]

end Coherent.Mixed

end QGCT.Masking
