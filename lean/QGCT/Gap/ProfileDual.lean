module

public import QGCT.Gap.ProfileExchange

/-!
# Dual prices for visible gates and invisible insertions

Scale ordinary gates to a>0 units and give each invisible insertion
z units. The resulting allowance z/a includes exact profile invariance
and every reciprocal sensitivity tolerance.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Slices

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n d a z b t : ℕ} {p : SubmodPrice n b} {q : Pool n → ℚ}

def Allows (d a z : ℕ) (p : SubmodPrice n b) : Prop :=
  ∀ S f, f ∈ hull d S → a*p.value (insert f S) ≤ a*p.value S + z*b

theorem allows_exact : Allows d 1 0 p ↔ ProfileInvariant d p.value := by
  constructor
  · intro h
    apply Sensitive.exact
    intro S f hf
    have hh : p.value (insert f S) ≤ p.value S := by simpa using h S f hf
    exact (Nat.mul_le_mul_left _ hh).trans (Nat.le_add_right _ _)
  intro h S f hf
  have hu := p.mono (Set.insert_subset hf (hull_extensive d S))
  rw [h.hull_eq] at hu
  simpa using hu

theorem allows_sensitive : Allows d (t+1) 1 p ↔ Sensitive d t p := by
  simp only [Allows,Sensitive,one_mul]

theorem load_div (q : Pool n → ℚ) (c : ℚ) (U : Multiset (Pool n)) :
    load (fun S => q S / c) U = load q U / c := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons x U ih => rw [← Multiset.singleton_add,load_add,load_add,load_single,load_single,ih,add_div]

theorem profile_feasible_iff (ha : 0 < a) :
    Feasible (profileRules n d a z) q ↔
      Feasible (rules n) (fun S => q S / a) ∧
      ∀ S f, f ∈ hull d S → q (insert f S) ≤ q S + z := by
  have hq : 0 < (a : ℚ) := Nat.cast_pos.mpr ha
  constructor
  · intro h
    constructor
    · intro m hm
      have hh := h _ ((mem_profileRules _).mpr (Or.inl ⟨m,hm,rfl⟩))
      rw [load_div,load_div,div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne',mul_comm _ (a : ℚ)]
      simpa only [scaleMove,Nat.cast_mul] using hh
    intro S f hf
    have hh := h _ ((mem_profileRules _).mpr (Or.inr ⟨S,f,hf,rfl⟩))
    simpa only [hiddenMove,load_single] using hh
  rintro ⟨h,hh⟩ m hm
  rcases (mem_profileRules _).mp hm with ⟨e,he,rfl⟩ | ⟨S,f,hf,rfl⟩
  · specialize h e he
    rw [load_div,load_div,div_le_iff₀ hq,add_mul,div_mul_cancel₀ _ hq.ne',
      mul_comm _ (a : ℚ)] at h
    simpa only [scaleMove,Nat.cast_mul] using h
  simpa only [hiddenMove,load_single] using hh S f hf

def scaledScore (a : ℕ) (p : SubmodPrice n b) (S : Pool n) := (a : ℚ)*score p S

@[simp] theorem scaledScore_empty (a : ℕ) (p : SubmodPrice n b) :
    scaledScore a p ∅ = 0 := by simp [scaledScore]

theorem allows_scaled (hb : 0 < b) : Allows d a z p ↔
    ∀ S f, f ∈ hull d S → scaledScore a p (insert f S) ≤ scaledScore a p S + z := by
  have hq : 0 < (b : ℚ) := Nat.cast_pos.mpr hb
  simp only [Allows,scaledScore,score,← mul_div_assoc,div_le_iff₀ hq,add_mul,
    div_mul_cancel₀ _ hq.ne']
  norm_cast

theorem Allows.feasible (hp : Allows d a z p) (ha : 0 < a) (hb : 0 < b) :
    Feasible (profileRules n d a z) (scaledScore a p) := by
  apply (profile_feasible_iff ha).mpr
  refine ⟨?_,(allows_scaled hb).mp hp⟩
  simpa only [scaledScore,mul_div_cancel_left₀ _ (Nat.cast_pos.mpr ha : 0 < (a : ℚ)).ne']
    using score_feasible p hb

theorem profile_realize (ha : 0 < a) (hq : Feasible (profileRules n d a z) q) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, Allows d a z p ∧
      ∀ S, scaledScore a p S = q S - q ∅ := by
  obtain ⟨hs,hh⟩ := (profile_feasible_iff ha).mp hq
  obtain ⟨b,hb,p,he⟩ := realize hs
  have hw (S) : scaledScore a p S = q S - q ∅ := by
    rw [scaledScore,he,← sub_div,mul_div_cancel₀ _ (Nat.cast_pos.mpr ha).ne']
  refine ⟨b,hb,p,(allows_scaled hb).mpr ?_,hw⟩
  intro S f hf
  rw [hw,hw]
  linarith only [hh S f hf]

theorem profile_optimal (d z : ℕ) (ha : 0 < a) (T : Pool n) :
    ∃ b : ℕ, 0 < b ∧ ∃ p : SubmodPrice n b, Allows d a z p ∧
      Optimal (profileRules n d a z) ∅ T (scaledScore a p) := by
  obtain ⟨q,hq⟩ := optimal_exists (profileRules n d a z) ∅ T ((profile_access _ _ _ _).prepare T)
  obtain ⟨b,hb,p,hp,he⟩ := profile_realize ha hq.feasible
  obtain ⟨Z,k,c,hk,hr,hh⟩ := hq.certificate
  exact ⟨b,hb,p,hp,hp.feasible ha hb,Z,k,c,hk,hr,by rw [scaledScore_empty,sub_zero,he,hh]⟩

end QGCT.Gap.Slices
