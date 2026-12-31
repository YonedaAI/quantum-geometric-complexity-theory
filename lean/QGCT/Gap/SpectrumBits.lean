module

public import QGCT.Gap.SpectrumPrefix

/-!
# Binary-size addition systems for prescribed generators

Each coefficient uses a row of successive binary quotients.
At most two additions per bit suffice, followed by the prefix
sum of the weighted amounts.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.Cover.Spectrum

open scoped Classical
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset Batch

variable {n m k b N l : ℕ}

namespace Bits

variable {a : Fin m → ℕ}

abbrev Vars (m k : ℕ) :=
  Fin (m+1) ⊕ Fin m ⊕ (Fin m × Fin (k+1)) ⊕ Fin m × Fin k

abbrev Eqs (m k : ℕ) :=
  Option (Fin m) ⊕ Fin m ⊕ Fin m × Fin k × Bool

theorem var_count (m k : ℕ) : Fintype.card (Vars m k) = 3*m+1+2*m*k := by
  simp [Vars]; ring

theorem eq_count (m k : ℕ) : Fintype.card (Eqs m k) = 1+2*m+2*m*k := by
  simp [Eqs]; ring

abbrev pref (i : Fin (m+1)) : Vars m k := .inl i
abbrev amount (i : Fin m) : Vars m k := .inr (.inl i)
abbrev part (i : Fin m) (j : Fin (k+1)) : Vars m k := .inr (.inr (.inl (i,j)))
abbrev twice (i : Fin m) (j : Fin k) : Vars m k := .inr (.inr (.inr (i,j)))

def bit (u : ℕ) (j : Fin k) := (u / 2^j.val) % 2 = 1

def row (a : Fin m → ℕ) : Eqs m k → Vars m k × Vars m k × Vars m k
  | .inl none => (pref 0,pref 0,pref 0)
  | .inl (some i) => (pref i.castSucc,part i 0,pref i.succ)
  | .inr (.inl i) => (part i (Fin.last k),part i (Fin.last k),part i (Fin.last k))
  | .inr (.inr (i,j,false)) => (part i j.succ,part i j.succ,twice i j)
  | .inr (.inr (i,j,true)) =>
    (twice i j,if bit (a i) j then amount i else pref 0,part i j.castSucc)

def program (a : Fin m → ℕ) (k : ℕ) : System (Vars m k) (Eqs m k) where
  unit := pref (Fin.last m)
  x e := (row a e).1
  y e := (row a e).2.1
  z e := (row a e).2.2

def coeff (u : ℕ) (i : Fin (k+1)) := u / 2^i.val

@[simp] theorem coeff_zero (u : ℕ) : coeff (k:=k) u 0 = u := by simp [coeff]

theorem coeff_last {u : ℕ} (h : u < 2^k) : coeff u (Fin.last k) = 0 :=
  Nat.div_eq_of_lt h

theorem step (u q : ℕ) (j : Fin k) :
    coeff u j.succ*q + coeff u j.succ*q + (if bit u j then q else 0) =
      coeff u j.castSucc*q := by
  have he : coeff u j.succ = u / 2^j.val / 2 := by
    simp [coeff,pow_succ,Nat.div_div_eq_div_mul]
  have ht := congrArg (fun z => z*q) (Nat.mod_add_div (u/2^j.val) 2)
  rw [he,coeff,Fin.val_castSucc,bit]
  simp only [add_mul,mul_assoc] at ht
  rcases Nat.mod_two_eq_zero_or_one (u/2^j.val) with h|h <;> simp [h] at ht ⊢ <;> omega

theorem extract (ha : ∀ i, a i < 2^k) (h : (program a k).Accepts N) :
    ∃ q : Fin m → ℕ, (∑ i, a i*q i) = N := by
  obtain ⟨t,ht⟩ := h
  let q i := t (amount i)
  have hp : t (pref 0) = 0 := by
    have : t (pref 0) + t (pref 0) = t (pref 0) := ht.add (.inl none)
    omega
  have hx (i) (j : Fin (k+1)) : t (part i j) = coeff (a i) j*q i := by
    induction j using Fin.reverseInduction with
    | last =>
      have : t (part i (Fin.last k)) + t (part i (Fin.last k)) = t (part i (Fin.last k)) :=
        ht.add (.inr (.inl i))
      rw [coeff_last (ha i),zero_mul]
      omega
    | cast j ih =>
      have hn : t (part i j.succ) + t (part i j.succ) = t (twice i j) :=
        ht.add (.inr (.inr (i,j,false)))
      have hg : t (twice i j) + t (if bit (a i) j then amount i else pref 0) =
          t (part i j.castSucc) := ht.add (.inr (.inr (i,j,true)))
      rw [← hg,← hn,ih,← step,apply_ite t,hp]
  have hy (i : Fin (m+1)) : t (pref i) = partialSum (fun l => a l*q l) i := by
    induction i using Fin.induction with
    | zero => rw [hp,partial_zero]
    | succ j ih =>
      have hg : t (pref j.castSucc) + t (part j 0) = t (pref j.succ) :=
        ht.add (.inl (some j))
      rw [← hg,ih,hx,coeff_zero,partial_succ]
  exact ⟨q,by simpa using (hy (Fin.last m)).symm.trans ht.start⟩


def assignment (a q : Fin m → ℕ) : Vars m k → ℕ
  | .inl i => partialSum (fun l => a l*q l) i
  | .inr (.inl i) => q i
  | .inr (.inr (.inl (i,j))) => coeff (a i) j*q i
  | .inr (.inr (.inr (i,j))) => coeff (a i) j.succ*q i + coeff (a i) j.succ*q i

theorem build (ha : ∀ i, a i < 2^k) (q : Fin m → ℕ) (hq : ∀ i, q i ≤ N)
    (he : (∑ i, a i*q i) = N) : (program a k).Accepts N := by
  have h (i) (j : Fin (k+1)) : coeff (a i) j*q i ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)).trans
      ((single_le_sum (s:=univ) (f:=fun i => a i*q i)
        (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq he)
  refine ⟨assignment a q,?_,?_,?_⟩
  · rintro (r|i|⟨i,j⟩|⟨i,j⟩)
    · exact (partial_bound _ _).trans_eq he
    · exact hq i
    · exact h i j
    exact (Nat.le_add_right _ _).trans ((step (a i) (q i) j).le.trans (h _ _))
  · exact (partial_last _).trans he
  rintro ((_ | i) | i | ⟨i,j,_|_⟩)
  · simp [program,row,pref,assignment]
  · simp [program,row,pref,part,assignment,partial_succ]
  · simp [program,row,part,assignment,coeff_last (ha i)]
  · rfl
  by_cases hb : bit (a i) j <;>
    simpa [program,row,part,twice,amount,pref,hb,assignment] using step (a i) (q i) j

theorem accepts (ha : ∀ i, a i < 2^k) (N : ℕ) :
    (program a k).Accepts N ↔ ∃ q : Fin m → ℕ, (∑ i, a i*q i) = N := by
  refine ⟨extract ha,?_⟩
  rintro ⟨w,hw⟩
  let q i := if a i = 0 then 0 else w i
  refine build ha q ?_ ?_
  · intro i
    by_cases hi : a i = 0
    · simp [q,hi]
    have he := (single_le_sum (s:=univ) (f:=fun i => a i*w i)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hw
    rw [show q i = w i by simp [q,hi]]
    exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hi)).trans he
  exact (sum_congr rfl fun i _ => by by_cases hi : a i = 0 <;> simp [q,hi]).trans hw

end Bits


end QGCT.Gap.Cover.Spectrum
