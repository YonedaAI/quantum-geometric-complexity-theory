module

public import QGCT.Joint.Spectrum

/-!
# A one-or-superpolynomial alternative for the joint spectrum
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Joint

open Cslib Cslib.Encoding Cslib.Complexity QGCT.Prefix
open QGCT.Deletion (Word)
open Turing.MultiTapeTM QGCT.Holography
open QGCT.Langlands.Arithmetic Matrix
variable {n r : ℕ} {f : Word → Bool} {b : Bool}

theorem one_of_correct (he : ∀ x, x ∈ sat.language ↔ f x = true)
    (hd : Dark f n b) : width f n b = 1 := by
  obtain ⟨y,hy,hy',hd⟩ := hd
  have hn : b ≠ true := by
    intro hb
    obtain ⟨w,hw⟩ := (Relay.row_iff hy).mp ((he _).mpr (hy'.trans hb))
    exact Bool.false_ne_true ((hd w).symm.trans hw)
  have hzero (w x : BitString n) : replies f n b w x = false := by
    unfold replies
    split
    · next h =>
      apply Bool.eq_false_iff.mpr
      intro hw
      exact hn (h.symm.trans ((he _).mp ((Relay.row_iff List.length_ofFn).mpr ⟨w,hw⟩)))
    rfl
  have hc : classes f n b = {fun _ => false} := by
    ext v
    rw [classes,mem_image,Finset.mem_singleton]
    constructor
    · rintro ⟨w,_,rfl⟩
      exact funext (hzero w)
    rintro rfl
    exact ⟨fun _ => false, mem_univ _,funext (hzero _)⟩
  simp [width,Sector,hc]

theorem large (h : P encBits ≠ NP encBits) (hf : ComputableInPolyTime f encBits encBool)
    (a d N : ℕ) : ∃ n ≥ N, ∃ b, Dark f n b ∧ a*(n+1)^d < width f n b := by
  obtain ⟨m,hm,r,hr,⟨C⟩⟩ := Relay.separation_iff.mp h f hf a d N
  exact ⟨m,hm,f C.base,dark_cloud C,hr.trans_le (cloud_width C)⟩

def Bounded (f : Word → Bool) :=
  ∃ a d : ℕ, ∀ n b, Dark f n b → width f n b ≤ a*(n+1)^d

theorem bounded_iff :
    P encBits = NP encBits ↔
    ∃ f, ComputableInPolyTime f encBits encBool ∧ Bounded f := by
  constructor
  · intro he
    have hp : sat.language ∈ P encBits := by rw [he]; exact sat.in_NP
    obtain ⟨f,hf,hh⟩ := mem_P.mp hp
    exact ⟨f,hf,1,0,fun n b hd => by rw [one_of_correct hh hd,pow_zero,one_mul]⟩
  rintro ⟨f,hf,a,d,hw⟩
  by_contra h
  obtain ⟨n,_,b,hd,hl⟩ := large h hf a d 0
  exact hl.not_ge (hw n b hd)

theorem unbounded_iff :
    P encBits ≠ NP encBits ↔ ∀ f, ComputableInPolyTime f encBits encBool →
    ∀ a d N : ℕ, ∃ n ≥ N, ∃ b, Dark f n b ∧ a*(n+1)^d < width f n b := by
  refine ⟨fun h _ hf => large h hf,?_⟩
  intro h he
  obtain ⟨f,hf,a,d,hw⟩ := bounded_iff.mp he
  obtain ⟨n,_,b,hd,hl⟩ := h f hf a d 0
  exact hl.not_ge (hw n b hd)
end QGCT.Joint
