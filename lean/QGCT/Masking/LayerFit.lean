module

public import QGCT.Masking.LayerProduct

/-!
# Fitting hidden tensors on every bounded sample

Dual separation converts detection of linear tests to simultaneous
pointwise fitting. The resulting translation fixes every address bit.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise

namespace Layers

variable {m k t s l d : ℕ}

theorem as_probe (Y : Fin t → BitString m) (L : (Fin t → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    ∃ w : Query m t, ∀ p, probe w p = L (fun i => p (Y i)) := by
  let e (i : Fin t) : Fin t → ZMod 2 := Pi.single i 1
  refine ⟨fun i => (Y i,bit.symm (L (e i))),fun p => ?_⟩
  have he : (fun i => p (Y i)) = ∑ i, p (Y i) • e i := by
    funext j
    rw [Finset.sum_apply,Fintype.sum_eq_single j]
    · simp [e]
    exact fun i hi => by simp [e,Pi.single_eq_of_ne hi.symm]
  rw [he,map_sum]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

def synthesis (A : Fin k → BitString m → ZMod 2) (Y : Fin t → BitString m) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin t → ZMod 2) where
  toFun z i := ∑ j, z j * A j (Y i)
  map_add' z u := by funext i; simp [add_mul,sum_add_distrib]
  map_smul' a z := by funext i; simp [mul_sum,mul_assoc]

theorem Forms.Detects.fit {F : Forms s l t} (hF : F.Detects)
    (h : Index s l → Bool) (Y : Fin t → BitString (s*l)) :
    ∃ z : BitString (count (s*l) t), ∀ i, mix F.row z (Y i) = payload h (Y i) := by
  have hmem : (fun i => payload h (Y i)) ∈ LinearMap.range (synthesis F.row Y) := by
    by_contra hn
    obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_notMem hn
    obtain ⟨w,hw⟩ := as_probe Y L
    obtain ⟨j,hj⟩ := hF w h (by rwa [hw])
    apply hj
    rw [hw,← LinearMap.mem_ker]
    apply hker
    refine ⟨Pi.single j 1,?_⟩
    funext i
    simp [synthesis,Pi.single_apply,ite_mul]
  obtain ⟨z,hz⟩ := hmem
  exact ⟨fun j => bit.symm (z j),fun i => by simpa [mix,synthesis] using congrFun hz i⟩

theorem Forms.Detects.fit_short {F : Forms s l t} (hF : F.Detects)
    (h : Index s l → Bool) (hd : d ≤ t) (Y : Fin d → BitString (s*l)) :
    ∃ z : BitString (count (s*l) t), ∀ i, mix F.row z (Y i) = payload h (Y i) := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨z,hz⟩ := hF.fit h (Fin.append Y (fun _ => origin _))
  exact ⟨z,fun i => by simpa using hz (Fin.castAdd p i)⟩

def shear (δ : BitString m → BitString k) (a : BitString (k+m)) :=
  Fin.append (shift (δ (back k m a)) (front k m a)) (back k m a)

theorem shear_inv (δ : BitString m → BitString k) : Function.Involutive (shear δ) := by
  intro a
  simp [shear,append_front_back]

def reference (A : Fin k → BitString m → ZMod 2) : BooleanFunction (k+m) :=
  fun x => bit.symm (mix A (front k m x) (back k m x))

def overlay (A : Fin k → BitString m → ZMod 2) (p : BitString m → ZMod 2) :
    BooleanFunction (k+m) :=
  fun x => reference A x ^^ bit.symm (p (back k m x))

theorem shear_read (A : Fin k → BitString m → ZMod 2) (δ : BitString m → BitString k)
    (a x : BitString (k+m)) :
    reference A (shift (shear δ a) x) =
      (reference A (shift a x) ^^ bit.symm (mix A (δ (back k m a)) (back k m (shift a x)))) := by
  have hf : front k m (shift (shear δ a) x) = shift (δ (back k m a)) (front k m (shift a x)) := by
    change shift (front k m (shear δ a)) _ = _
    simp only [shear,front_append]
    funext i
    simp [shift,front]
  have hb : back k m (shift (shear δ a) x) = back k m (shift a x) := by
    change shift (back k m (shear δ a)) _ = _
    rw [shear,back_append]
    rfl
  simp only [reference,hf,hb,mix,shift,bit_xor,add_mul,sum_add_distrib,bit_add]

theorem Forms.Detects.shears {F : Forms s l t} (hF : F.Detects)
    (h : Index s l → Bool) (hd : d ≤ t)
    (xs : Fin d → BitString (count (s*l) t+s*l)) :
    ∃ δ : BitString (s*l) → BitString (count (s*l) t), ∀ a i,
      overlay F.row (payload h) (shift a (xs i)) =
        reference F.row (shift (shear δ a) (xs i)) := by
  let ys (v : BitString (s*l)) (i : Fin d) := shift v (back _ _ (xs i))
  choose δ hδ using fun v => hF.fit_short h hd (ys v)
  refine ⟨δ,fun a i => ?_⟩
  rw [overlay,shear_read]
  exact congrArg (fun z => reference F.row (shift a (xs i)) ^^ bit.symm z)
    (hδ (back _ _ a) i).symm

theorem Forms.Detects.sample {F : Forms s l t} (hF : F.Detects)
    (h : Index s l → Bool) :
    SampleAgreement (overlay F.row (payload h)) (reference F.row) t := by
  intro d hd xs
  obtain ⟨δ,hδ⟩ := hF.shears h hd xs
  exact ⟨(shear_inv δ).toPerm _,shear_inv δ,hδ⟩

end Layers

end QGCT.Masking
