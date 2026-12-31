module

public import QGCT.Masking.RigiditySupport

/-!
# Exact reconstruction at a prescribed number of accepting inputs

The exceptional counts form a finite arithmetic progression. Each is
realized by an explicit address pair or its complement. The necessity
uses all sign tensors through the prescribed order. The construction
gives the stronger matching by sample-dependent involutions.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open Rigidity

variable {n d t : ℕ} {f g : BooleanFunction n}

def complement (f : BooleanFunction n) : BooleanFunction n := fun x => !(f x)

theorem complement_count (f : BooleanFunction n) :
    Phase.count (complement f) = 2^n - Phase.count f := by
  have he : Phase.count f + Phase.count (complement f) = 2^n := by
    simpa [Phase.count,Quantum.accepting,complement,BitString] using
      card_filter_add_card_filter_not (s := (univ : Finset (BitString n))) (fun x => f x = true)
  omega

theorem SampleAgreement.compl (h : SampleAgreement f g d) :
    SampleAgreement (complement f) (complement g) d := by
  intro ℓ hl xs
  obtain ⟨e,hi,he⟩ := h _ hl xs
  exact ⟨e,hi,fun a i => congrArg Bool.not (he a i)⟩

theorem IsTranslate.compl (h : IsTranslate f g) : IsTranslate (complement f) (complement g) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,rfl⟩

@[simp] theorem complement_complement (f : BooleanFunction n) : complement (complement f) = f := by
  funext; simp [complement]

theorem translate_of_at_most_one (he : Phase.count f = Phase.count g)
    (hl : Phase.count f ≤ 1) : IsTranslate f g := by
  by_cases hz : Phase.count f = 0
  · have hf : ¬ ∃ x, f x = true := fun h => (Phase.count_pos f).mpr h |>.ne' <| hz
    have hg : ¬ ∃ x, g x = true := fun h => (Phase.count_pos g).mpr h |>.ne' <| he.symm.trans hz
    push Not at hf hg
    exact ⟨fun _ => false, funext fun x => by simp [hf,hg]⟩
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (Quantum.accepting f).card = 1 from
    show Phase.count f = 1 by omega)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (Quantum.accepting g).card = 1 from
    show Phase.count g = 1 by omega)
  have hf (x : BitString n) : f x = true ↔ x = a := by
    simpa [Quantum.accepting] using (show x ∈ Quantum.accepting f ↔ x = a by rw [ha,mem_singleton])
  have hg (x : BitString n) : g x = true ↔ x = b := by
    simpa [Quantum.accepting] using (show x ∈ Quantum.accepting g ↔ x = b by rw [hb,mem_singleton])
  refine ⟨shift a b, funext fun x => ?_⟩
  have hx : shift (shift a b) x = b ↔ x = a := by
    have h0 : shift (shift a b) a = b := by
      funext i
      simp [shift,Bool.xor_comm (b i) (a i)]
    exact ⟨fun h => (translate (shift a b)).injective (h.trans h0.symm), fun h => h.symm ▸ h0⟩
  exact Bool.eq_iff_iff.mpr ((hf x).trans ((hg (shift (shift a b) x)).trans hx).symm)

theorem Agreement.countRange_pos (h : Agreement f g d) (hd : 1 ≤ d)
    (hn : ¬ IsTranslate f g) : CountRange n d (Phase.count f) := by
  by_cases h2 : 2 ≤ d
  · exact h.countRange h2 hn
  have he := h.count_eq hd
  have hu : 2 ≤ Phase.count f := by
    by_contra! hx
    exact hn (translate_of_at_most_one he (by omega))
  have hl : 2 ≤ 2^n - Phase.count f := by
    by_contra! hx
    have ht := translate_of_at_most_one (f := complement f) (g := complement g)
      (by rw [complement_count,complement_count,he]) (by rw [complement_count];omega)
    exact hn (by simpa using ht.compl)
  rw [show d = 1 by omega]
  exact ⟨by simp,by simpa using le_min hu hl⟩

theorem CountRange.exists_pair (hd : 1 ≤ d) (h : CountRange n d t) :
    ∃ f g : BooleanFunction n, Phase.count f = t ∧ Phase.count g = t ∧
      SampleAgreement f g d ∧ ¬ IsTranslate f g := by
  have hw := h.width hd
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ n by omega)
  have hdiv : 2^(d-1) ∣ min t (2^(d+p)-t) := by
    rcases min_choice t (2^(d+p)-t) with ht|ht
    · exact ht.symm ▸ h.1
    rw [ht]
    exact Nat.dvd_sub (pow_dvd_pow _ (by omega)) h.1
  obtain ⟨r,hr⟩ := hdiv
  have hl : d+1 ≤ r := by
    have he := h.2
    rw [hr,Nat.mul_comm _ r] at he
    exact Nat.le_of_mul_le_mul_right he (by positivity)
  have hpow : 2^(d+p) = 2 * (2^(d-1)*2^p) := by
    rw [pow_add,show 2^d = 2 * 2^(d-1) by rw [← pow_succ',Nat.sub_add_cancel hd],mul_assoc]
  have hu : r ≤ 2^p := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(d-1))
    omega
  obtain ⟨f,g,hf,hg,ha,hn⟩ := assigned_exists hd hl hu
  rcases min_choice t (2^(d+p)-t) with ht|ht
  · exact ⟨f,g,by omega,by omega,ha,hn⟩
  have hp : 0 < 2^(d-1)*r := Nat.mul_pos (by positivity) (by omega)
  refine ⟨complement f,complement g,?_,?_,ha.compl,fun he => hn (by simpa using he.compl)⟩
  · rw [complement_count,hf]
    omega
  · rw [complement_count,hg]
    omega

theorem fixed_count_collision_iff (hd : 1 ≤ d) (n t : ℕ) :
    (∃ f g : BooleanFunction n, Phase.count f = t ∧ Phase.count g = t ∧
      Agreement f g d ∧ ¬ IsTranslate f g) ↔ CountRange n d t := by
  constructor
  · rintro ⟨f,g,rfl,_,ha,hn⟩
    exact ha.countRange_pos hd hn
  intro h
  obtain ⟨f,g,hf,hg,ha,hn⟩ := h.exists_pair hd
  exact ⟨f,g,hf,hg,ha.agreement,hn⟩

theorem fixed_count_sample_collision_iff (hd : 1 ≤ d) (n t : ℕ) :
    (∃ f g : BooleanFunction n, Phase.count f = t ∧ Phase.count g = t ∧
      SampleAgreement f g d ∧ ¬ IsTranslate f g) ↔ CountRange n d t := by
  constructor
  · rintro ⟨f,g,rfl,_,ha,hn⟩
    exact ha.agreement.countRange_pos hd hn
  exact CountRange.exists_pair hd

end QGCT.Masking
