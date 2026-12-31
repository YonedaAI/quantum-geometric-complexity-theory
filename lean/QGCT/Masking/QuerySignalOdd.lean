module

public import QGCT.Masking.QuerySignalBalance

/-!
# Odd orders alone cannot activate coarser measurements
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Cslib Finset

namespace QGCT.Masking

open QGCT.Moments Filter Asymptotics
open scoped Classical

namespace Coherent.Quotients.Fusion

open Mixed (Schedule Band pair)
open Magnitude (Signed Enough)
open Joint (union)

variable {α a b v : ℝ} {n m r c d k j : ℕ} {M N : Magnitude.Tests}
    {U V : ℕ → Set ℕ} {W X : Schedule} {D Q : ℕ → ℕ}


open Magnitude (extent Resource)
open QGCT.Voting

variable {s x y t p l u : ℕ} {f g : BooleanFunction n} {ε : ℝ} {R : Resource}
    {B F G A : ℕ → ℕ}

variable {C E : Magnitude.Tests} {T : ℕ → ℕ} {L z : ℝ}

open Noise (balance emptyTable rest push)
open Free (masked)

/-- An even observation large enough to certify depth `r`. -/
def Present (W : Schedule) (r n : ℕ) :=
  ∃ t ≥ 2^r, ∃ c, c+1 ∈ W n (2*t)

theorem balanced_half (hb : 0 < b) (hf : Noise.edits f (emptyTable n) ≤ r)
    (hg : Noise.edits g (emptyTable n) ≤ r) (ht : t ≤ s) (hc : c ≤ s)
    (he : 32*(s:ℝ)^3*r*b^(n+1) ≤ 2^(n+1)) :
    Free.Agrees (balance f) (balance g) c t (1/(2*b^(n+1))) := by
  apply (Free.of_close (close_balanced_edits hf hg t) c).mono
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (s:ℝ)*(8*(s:ℝ)^2*r)*(2*b^(n+1)) := by gcongr
    _ = 32*(s:ℝ)^3*r*b^(n+1)/2 := by ring
    _ ≤ 2^(n+1)/2 := by gcongr
    _ = _ := by rw [pow_succ (2:ℝ) n]; ring

theorem odd_reads (ha : 0 < a) (h : ¬Present W 0 (n+1)) (f g : BooleanFunction n) :
    Mixed.Reads W a (n+1) (balance f) (balance g) := by
  intro d c hc xs
  have he : moment (balance f) xs ^ c = moment (balance g) xs ^ c := by
    rcases Nat.eq_zero_or_pos c with rfl|hp
    · simp
    rcases Nat.eq_zero_or_pos d with rfl|hd
    · simp [moment]
    rcases Nat.even_or_odd d with he|ho
    · obtain ⟨t,ht⟩ := he
      exact (h ⟨t,by simp; omega,c-1,by rw [Nat.sub_add_cancel hp,show 2*t=d by omega]; exact hc⟩).elim
    rw [Noise.balanced_odd f ho,Noise.balanced_odd g ho]
  rw [he,sub_self,abs_zero,zero_div]
  positivity

theorem leading_fixed {n : ℕ} [NeZero n] (hp : 0 < m) (hl : m ≤ n) :
    ∃ P : Chart n m, P.Fixed (fun x => x 0) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hl
  obtain ⟨P,hP⟩ := front_chart m l
  refine ⟨P,fun x y he => ?_⟩
  rw [hP] at he
  exact congrFun he ⟨0,hp⟩

theorem leading_tree (hp : 0 < m) (hl : m ≤ n+1) (r : ℕ) :
    Tree m r (balance (emptyTable n)) := by
  obtain ⟨P,hP⟩ := leading_fixed hp hl
  apply Tree.fixed (P := P)
  intro x y he
  simp only [balance,emptyTable,hP x y he]

end Coherent.Quotients.Fusion

end QGCT.Masking
