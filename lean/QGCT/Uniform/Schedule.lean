module

public import QGCT.Uniform.Atoms
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Scheduling fresh, disjoint pairs of words

Every target receives intervals of the form [M,M²) arbitrarily late.
The sequence itself is obtained by choice. The index of the requested
target in a given interval does not give the pair of words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Cslib Cslib.Complexity Cslib.Encoding Filter

namespace QGCT.Uniform

abbrev Word := List Bool
abbrev Pairs := (ℕ × Bool) ↪ Word

def slot (n : ℕ) := (Nat.unpair (Nat.log 2 (Nat.log 2 n))).1

def Bursts (a : ℕ → Prop) := ∀ t : ℕ, ∃ M ≥ t, ∀ n, M ≤ n → n < M^2 → a n

theorem slot_bursts (i : ℕ) : Bursts (fun n => slot n = i) := by
  intro t
  let j := Nat.pair i t
  have hj : t ≤ j := Nat.right_le_pair _ _
  refine ⟨2^(2^j),hj.trans ((Nat.lt_two_pow_self (n := j)).le.trans Nat.lt_two_pow_self.le),
    fun n hn hn' => ?_⟩
  have h : Nat.log 2 (Nat.log 2 n) = j := by
    apply Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_log_of_pow_le (by decide) hn)
    rw [← pow_mul, ← pow_succ] at hn'
    exact Nat.log_lt_of_lt_pow (ne_of_gt (lt_of_lt_of_le (by positivity) hn)) hn'
  simp [slot,h,j]

theorem Bursts.mono {a b : ℕ → Prop} (ha : Bursts a) (h : ∀ n, a n → b n) : Bursts b := by
  intro t
  obtain ⟨M,hM,hM'⟩ := ha t
  exact ⟨M,hM,fun n hn hn' => h n (hM' n hn hn')⟩

theorem Bursts.often {a : ℕ → Prop} (h : Bursts a) : ∃ᶠ n in atTop, a n := by
  apply frequently_atTop.mpr
  intro t
  obtain ⟨M,hM,hm⟩ := h (t+2)
  exact ⟨M,by omega,hm M le_rfl (by nlinarith)⟩

theorem fresh (b : ℕ → Set Word) (hb : ∀ i, b i ∈ P encBits)
    (A B : ℕ → Set Word) (hd : ∀ n, Disjoint (A n) (B n))
    (ha : ∀ n, ¬ Cuts encBits (A n) (B n)) :
    ∃ e : Pairs, ∀ n, e (n,false) ∈ A n ∧ e (n,true) ∈ B n ∧
      Same b n (e (n,false)) (e (n,true)) := by
  classical
  let code : Word → ℕ := Encodable.encode
  have hpick (n t : ℕ) : ∃ u : Bool → Word,
      u false ∈ A n ∧ u true ∈ B n ∧ Same b n (u false) (u true) ∧
      (∀ i, t < code (u i)) := by
    obtain ⟨x,y,hx,hy,hxa,hya,hxy⟩ := split_pair b hb n (hd n) (ha n)
      ((Set.finite_Iic t).preimage (show Set.InjOn code _ from Encodable.encode_injective.injOn))
    refine ⟨fun i => if i then y else x,hxa,hya,hxy,?_⟩
    intro i
    cases i
    · exact lt_of_not_ge hx
    exact lt_of_not_ge hy
  choose u hu using hpick
  let t : ℕ → ℕ := Nat.rec 0 fun n v => max (code (u n v false)) (code (u n v true))
  let e (n : ℕ) := u n (t n)
  have hi (n : ℕ) (i : Bool) : t n < code (e n i) := (hu n (t n)).2.2.2 i
  have hj (n : ℕ) (i : Bool) : code (e n i) ≤ t (n+1) := by
    cases i
    · exact le_max_left _ _
    exact le_max_right _ _
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun n => (hi n false).trans_le (hj n false)
  have hk {n m : ℕ} (i j : Bool) (hn : n < m) : code (e n i) < code (e m j) :=
    lt_of_le_of_lt ((hj _ _).trans (ht.monotone hn)) (hi _ _)
  have hinj : Function.Injective (fun a : ℕ × Bool => e a.1 a.2) := by
    rintro ⟨n,i⟩ ⟨m,j⟩ (he : e n i = e m j)
    rcases lt_trichotomy n m with h|rfl|h
    · exact False.elim ((hk i j h).ne (congrArg code he))
    · have hf : e n false ≠ e n true := by
        intro h'
        have h₀ : e n false ∈ A n := (hu n (t n)).1
        rw [h'] at h₀
        exact Set.disjoint_left.mp (hd n) h₀ (hu n (t n)).2.1
      cases i <;> cases j
      · rfl
      · exact False.elim (hf he)
      · exact False.elim (hf he.symm)
      rfl
    exact False.elim ((hk j i h).ne (congrArg code he.symm))
  exact ⟨⟨_,hinj⟩,fun n => ⟨(hu n (t n)).1,(hu n (t n)).2.1,(hu n (t n)).2.2.1⟩⟩

end QGCT.Uniform
