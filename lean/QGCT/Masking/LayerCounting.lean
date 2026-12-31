module

public import QGCT.Masking.LayerCircuit

/-!
# Large classes at bounded order and bounded degree

At most quartic size suffices for the reference. The whole class has
bounded degree, identical top part, and exact simultaneous matching on
every bounded sample. The coefficients of the hidden tensor can be read
off on the one-hot inputs.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Noise QGCT.Moments QGCT.Voting

namespace Layers

variable {m n r k t s l : ℕ}

theorem low_back {p : BitString m → ZMod 2} (hp : FieldLow r p) (k : ℕ) :
    FieldLow r (fun x => p (back k m x)) := by
  induction r generalizing p with
  | zero => exact fun x => hp _
  | succ r ih =>
    intro v
    exact ih (hp (back k m v))

theorem Forms.low_reference (F : Forms s l t) :
    Low (s+2) (reference F.row) := by
  apply FieldLow.boolean
  simp only [reference,Equiv.apply_symm_apply]
  let k := count (s*l) t
  apply FieldLow.sum _ (fun i x => bit (front k (s*l) x i) * F.row i (back k (s*l) x))
  exact fun i _ => (low_back (F.low i) k).mul_linear
    (l := fun x => bit (front k (s*l) x i)) (fun _ _ => bit_xor _ _)

theorem Forms.low_part (F : Forms s l t) (h : Index s l → Bool) :
    Low (s+1) (combine (overlay F.row (payload h)) (reference F.row)) := by
  have hh : combine (overlay F.row (payload h)) (reference F.row) =
      fun x => bit.symm (payload h (back _ _ x)) := by
    funext x
    cases hh : reference F.row x <;> simp [combine,overlay,hh]
  rw [hh]
  apply FieldLow.boolean
  simp only [Equiv.apply_symm_apply]
  exact low_back (payload_low h) _

theorem Forms.low_overlay (F : Forms s l t) (h : Index s l → Bool) :
    Low (s+2) (overlay F.row (payload h)) := by
  have he := (F.low_part h).mono.add F.low_reference
  have hh : combine (combine (overlay F.row (payload h)) (reference F.row)) (reference F.row)
      = overlay F.row (payload h) := by funext; simp [combine]
  rwa [hh] at he

theorem Forms.read (F : Forms s l t) (h : Index s l → Bool) (i : Index s l) :
    overlay F.row (payload h) (Fin.append (origin _) (spike i)) = h i := by
  simp [overlay,reference,mix,origin,payload_read]

theorem Forms.inj (F : Forms s l t) : Function.Injective (fun h => overlay F.row (payload h)) := by
  intro h h' he
  funext i
  exact (F.read h i).symm.trans ((congrFun he _).trans (F.read h' i))

def Partners (g : BooleanFunction n) (s t : ℕ) :=
  {f : BooleanFunction n | Low (s+2) f ∧ Low (s+1) (combine f g) ∧ SampleAgreement f g t}

theorem Forms.Detects.many {F : Forms s l t} (hF : F.Detects) :
    2^(l^s) ≤ (Partners (reference F.row) s t).ncard := by
  have he : Nat.card (Index s l → Bool) = 2^(l^s) := by
    simp [Nat.card_eq_fintype_card,Index]
  rw [← he,← Set.ncard_range_of_injective F.inj]
  apply Set.ncard_mono
  rintro _ ⟨h,rfl⟩
  exact ⟨F.low_overlay h,F.low_part h,hF.sample h⟩

theorem many (hn : count (s*l) t + s*l ≤ n) :
    ∃ g : BooleanFunction n, Low (s+2) g ∧ size g ≤ budget s l t ∧
      2^(l^s) ≤ (Partners g s t).ncard := by
  obtain ⟨F,hF⟩ := forms_exist s l t
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine ⟨pad p (reference F.row),F.low_reference.pad p,
    (complexity_pad _ _).trans F.reference_size,?_⟩
  have hc := hF.many
  rw [← Set.ncard_image_of_injective _ (pad_injective _ p)] at hc
  apply hc.trans
  apply Set.ncard_mono
  rintro _ ⟨f,⟨hf,hd,he⟩,rfl⟩
  exact ⟨hf.pad p,hd.pad p,he.pad p⟩

theorem witness (hl : 0 < l) (hs : 2^s ≤ n) (hn : count (s*l) t + s*l ≤ n) :
    ∃ f g : BooleanFunction n, Low (s+2) g ∧ size g ≤ ceiling n ∧
      f ∈ Partners g s t ∧ l^s ≤ classExponent n (batchSize f) := by
  obtain ⟨g,hg,hu,hc⟩ := many hn
  obtain ⟨f,hf,hp⟩ := class_lower _ hc
  exact ⟨f,g,hg,hu.trans (budget_le hl hs hn),hf,hp⟩

end Layers

end QGCT.Masking
