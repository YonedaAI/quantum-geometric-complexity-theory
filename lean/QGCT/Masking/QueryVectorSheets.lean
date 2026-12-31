module

public import QGCT.Masking.QueryVectorFirstSite

/-!
# A partition of the active rows by bijective read maps
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion.Parallel

open QGCT.Batch QGCT.Voting Cslib.Circuits
open Noise (shift_assoc combine diff oneBit)

variable {n j k d m p l w : ℕ} {α β γ v b ε : ℝ}

variable {E : Encoder n j} {r : ℕ}

def Encoder.live (E : Encoder n j) := univ.filter fun x => E.mask x = true

/-- A partition into faces on which the active read map runs through the full alphabet. -/
structure Sheets (E : Encoder n j) (w : ℕ) where
  point : BitString w × BitString j ↪ BitString n
  read : ∀ a y, E.read (point (a,y)) = y
  active : ∀ a y, E.mask (point (a,y)) = true
  total : #E.live = 2^(w+j)

theorem Sheets.image (C : Sheets E w) :
    univ.image C.point = E.live := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨⟨a,y⟩,_,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,C.active a y⟩
  rw [C.total,card_image_of_injective _ C.point.injective,card_univ,Fintype.card_prod,
    rows,rows,pow_add]

theorem Sheets.count (C : Sheets E w) (P : BitString n → Prop) [DecidablePred P] :
    #{x ∈ E.live | P x} = ∑ a, #{y | P (C.point (a,y))} := by
  rw [← C.image,filter_image,card_image_of_injective _ C.point.injective]
  simpa [← sum_filter] using Fintype.sum_prod_type
    (fun p => if P (C.point p) then 1 else (0:ℕ))

theorem Sheets.write (C : Sheets E w) (U : Payload j) (a : BitString w) (y : BitString j) :
    E.write U (C.point (a,y)) = shift (E.base (C.point (a,y))) (U y) := by
  funext i
  simp [Encoder.write,Encoder.offset,C.read,C.active,shift,Bool.xor_comm]

def Sheets.seed {K : Type*} [Field K] [Algebra (ZMod 2) K] (B : BinaryBasis j K) :
    Sheets (Parallel.seed B 3) (3*j) where
  point := ⟨fun p => Fin.append p.1 p.2,by
    rintro ⟨a,y⟩ ⟨b,z⟩ h
    change Fin.append a y = Fin.append b z at h
    have ha := congrArg (front (3*j) j) h
    have hb := congrArg (back (3*j) j) h
    simp only [front_append,back_append] at ha hb
    exact Prod.ext ha hb⟩
  read a y := back_append a y
  active _ _ := rfl
  total := by simp [Encoder.live,Parallel.seed]

def Sheets.extend (C : Sheets E w) (p : ℕ) : Sheets (E.extend p) (w+j) where
  point := ⟨fun q => glue (C.point (front w j q.1,q.2)) (back w j q.1) (origin p),by
    rintro ⟨a,y⟩ ⟨b,z⟩ h
    change glue (C.point (front w j a,y)) (back w j a) (origin p) =
      glue (C.point (front w j b,z)) (back w j b) (origin p) at h
    have ha := congrArg old h
    have hb := congrArg aux h
    simp only [old_glue,aux_glue] at ha hb
    have hv := C.point.injective ha
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hv
    apply Prod.ext _ h₂
    exact (append_front_back a).symm.trans
      ((congrArg₂ Fin.append h₁ hb).trans (append_front_back b))⟩
  read a y := by simp [Encoder.extend,C.read]
  active a y := by simp [Encoder.extend,C.active,hit]
  total := by
    change Noise.weight (E.extend p).mask = _
    rw [E.weight,pow_add]
    have hh : Noise.weight E.mask = _ := C.total
    rw [hh,mul_comm]


end Coherent.Quotients.Fusion.Parallel

end QGCT.Masking
