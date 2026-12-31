module

public import QGCT.Gap.ZoneTrim

/-!
# Replacing auxiliary pools by reusable empty slots

Preparation of a fixed reserve is charged once. A final reset
recovers all slots used to build it. Remainders are handled with
a second fixed supply of empty slots.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Library.Zone

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n b c d k s t N : ℕ} {S T U V : Pool n} {f : BooleanFunction n}

variable {D : Set (Pool n)} {p q : Pool n → ℚ} {r a : ℚ}

variable {A : Multiset (Pool n)}

def Buffered (D : Set (Pool n)) (T : Pool n) (b N c : ℕ) :=
  Run (moves D) (b • {∅} + N • {∅}) (b • {∅} + N • {T}) c

theorem Buffered.add {e : ℕ} (h : Buffered D T b N c) (g : Buffered D T d k e) :
    Buffered D T (b+d) (N+k) (c+e) := by
  unfold Buffered at *
  have hu := h.add g
  simp only [add_nsmul]
  rw [add_add_add_comm,add_add_add_comm _ (d • ({∅} : Multiset (Pool n))) _ (k • {T})]
  exact hu

theorem Prepared.single (h : Prepared D) (ht : T ∈ D) :
    ∃ b c, ∀ N, Buffered D T b N (N*c) := by
  obtain ⟨b,c,hc⟩ := h T ht
  have hr : Buffered D T b 1 c := by simpa only [Buffered,one_nsmul]
  refine ⟨b,c,fun N => ?_⟩
  simpa only [Buffered,mul_one] using Run.iterate hr N

theorem Prepared.many (h : Prepared D) (hz : Kept D A) :
    ∃ b c : ℕ, Run (moves D) (b • {∅} + A.card • {∅}) (b • {∅} + A) c := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp only [Multiset.card_zero,zero_smul]; exact .refl _⟩
  | cons a Z ih =>
    rw [← Multiset.singleton_add,kept_add,kept_one] at hz
    obtain ⟨b,c,hc⟩ := h a hz.1
    obtain ⟨d,e,he⟩ := ih hz.2
    refine ⟨b+d,c+e,?_⟩
    rw [Multiset.card_cons,succ_nsmul',← Multiset.singleton_add,add_nsmul,
      add_add_add_comm,add_add_add_comm _ (d • ({∅} : Multiset (Pool n))) _ Z]
    exact hc.add he

theorem Prepared.period (h : Prepared D) (hd : Down D) (hz : Kept D A)
    (hr : Run (moves D) (A + k • {∅}) (A + k • {T}) c) :
    ∃ b C, ∀ m, Buffered D T b (m*k) (C + m*c) := by
  obtain ⟨b,C,hp⟩ := h.many hz
  refine ⟨b+A.card,C,fun m => ?_⟩
  have h₁ := (hp.right ((m*k) • {∅})).trans (by
    rw [add_assoc]
    exact (hr.iterate m).left (b • {∅}) :
    Run (moves D) (b • {∅} + A + (m*k) • {∅}) (b • {∅} + (A + (m*k) • {T})) (m*c))
  have h₂ := ((hd.reset_all hz).right ((m*k) • {T})).left (b • {∅})
  unfold Buffered
  rw [add_nsmul]
  simpa only [add_assoc,add_zero] using h₁.trans h₂

theorem Prepared.every (h : Prepared D) (hd : Down D) (hz : Kept D A) (ht : T ∈ D)
    (hk : 0 < k) (hr : Run (moves D) (A + k • {∅}) (A + k • {T}) c) :
    ∃ b C, ∀ N : ℕ, ∃ d, Buffered D T b N d ∧ d ≤ (N/k)*c + C := by
  obtain ⟨b,C,hb⟩ := h.period hd hz hr
  obtain ⟨e,E,he⟩ := h.single ht
  refine ⟨b+e,C+k*E,fun N => ?_⟩
  have hu := (hb (N/k)).add (he (N%k))
  rw [Nat.mul_comm (N/k),Nat.div_add_mod] at hu
  exact ⟨_,hu,by have hh := Nat.mul_le_mul_right E (Nat.mod_lt N hk).le; omega⟩

theorem Buffered.lower (h : Buffered D T b N c) : N*maximumPrice T ≤ c := by
  obtain ⟨e,he,p,hp⟩ := maximumPrice_attained T
  have hm := Run.reserve_bound h (p := score p) (fun m hm => score_feasible p he m (genuine D hm))
  rw [score_empty,sub_zero] at hm
  rw [← hp,← score_cast]
  exact_mod_cast hm

end QGCT.Gap.Library.Zone
