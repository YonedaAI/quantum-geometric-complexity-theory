module

public import QGCT.Catalog.SATCensus

/-!
# Hard negative instances against every sound candidate

For the indicated width threshold, only a bounded number of
negative addresses can be handled by any cheap sound language,
even after taking their union over all possible implementations.
The threshold can grow with the word length.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace QGCT.Catalog.Split

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM
open QGCT.Prefix

variable {d p m b : ℕ}

open _root_.Turing Finset

variable {k h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {R : Finset (Name d)}

namespace Census

open Paired

variable {u : ℕ} {L : Set (List Bool)}

def threshold (m u : ℕ) := (m-19)*(u+1)

def Hard (m u : ℕ) (x : List Bool) :=
  x.length = m ∧ x ∉ sat.language ∧
    ∀ L, Positive L m → x ∉ L → threshold m u ≤ price L m

theorem hard_of_unseen (i : Name d) (hi : i ∉ seen d p (threshold (span d p) u - 1)) :
    Hard (span d p) u (sample p i i) := by
  refine ⟨sample_length _ _ _,by simp [sample_sat],fun L hL hx => ?_⟩
  by_contra! hh
  exact hi ((seen_iff i).mpr ⟨L,price_le.mp (by omega),hL,hx⟩)

theorem rare (p u : ℕ) (hd : 0 < d) :
    (univ.filter (fun i : Name d => ¬ Hard (span d p) u (sample p i i))).card <
      2^(exponent u) := by
  have hp : 0 < threshold (span d p) u := Nat.mul_pos (by unfold span; omega) (Nat.succ_pos _)
  have hh : threshold (span d p) u - 1 < threshold (span d p) u := by omega
  refine lt_of_le_of_lt (card_le_card ?_) (seen_card hd hh)
  exact fun i hi => by_contra (fun hn => (mem_filter.mp hi).2 (hard_of_unseen i hn))

theorem hard (he : exponent u < d) (p : ℕ) :
    ∃ i : Name d, Hard (span d p) u (sample p i i) := by
  by_contra! hn
  have hh := rare p u (show 0 < d by omega)
  simp [hn,Name] at hh
  exact hh.not_ge (Nat.pow_le_pow_right (by decide) he.le)

def start (u : ℕ) := 16 * (exponent u + 1) + 203

theorem everywhere (hm : start u ≤ m) :
    ∃ x, Hard m u x := by
  unfold start at hm
  obtain ⟨d,p,he,_,hd⟩ := exact_length (show 203 ≤ m by omega)
  obtain ⟨i,hi⟩ := hard (show exponent u < d by omega) p
  exact ⟨sample p i i,he ▸ hi⟩

theorem hard_negative (hm : start u ≤ m) :
    ∃ x : List Bool, x.length = m ∧ x ∉ sat.language ∧
      ∀ L, Positive L m → x ∉ L → (m-19)*(u+1) ≤ price L m :=
  everywhere hm

theorem one_word (hm : start u ≤ m) :
    ∃ x : List Bool, x.length = m ∧ x ∉ sat.language ∧
      ∀ (k : ℕ) (Q : Type) (_ : Finite Q) (M : MultiTapeTM k Bool Q) (T S : ℕ) L,
        Slice M L m T S → Positive L m → x ∉ L →
        (m-19)*(u+1) ≤ costBits k Q T S * T := by
  obtain ⟨x,hx,hn,hh⟩ := hard_negative hm
  exact ⟨x,hx,hn,fun k Q hQ M T S L h hL hu =>
    (hh L hL hu).trans (price_le.mpr ⟨k,Q,hQ,M,T,S,h,le_rfl⟩)⟩

end Census

end QGCT.Catalog.Split
