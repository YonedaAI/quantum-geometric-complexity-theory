module

public import QGCT.Contextual.Boolean

/-!
# A bounded-size test using only parities

A common basis of d input wires makes all parity tests available for
a fixed cost. At a nonincident pair the price of each missing parity
is at most the cost of a single XOR.
-/

@[expose] public section
noncomputable section
open scoped Classical
open Cslib Finset

namespace QGCT.Contextual

variable {d n b : ℕ}

lemma parity_flip (a c y : BitString d) :
    parity (flip a c) y = (parity a y ^^ parity c y) := by
  have hs : sign (flip a c) y = sign a y * sign c y := by
    rw [sign_comm, sign_flip, sign_comm y a, sign_comm y c]
  rcases sign_cases a y with ha | ha <;> rcases sign_cases c y with hc | hc <;>
    norm_num [parity, hs, ha, hc]

lemma parity_atom (y : BitString d) (j : Fin d) :
    parity (fun i => decide (i=j)) y = y j := by
  rw [parity, sign_comm, sign_atom]
  cases y j <;> norm_num

lemma parity_cancel (a c y : BitString d) :
    (parity a y ^^ parity (flip a c) y) = parity c y := by
  rw [parity_flip]
  cases parity a y <;> simp

def bits (s : Finset (Fin d)) : BitString d := fun i => decide (i ∈ s)

lemma bits_step {j : Fin d} {s : Finset (Fin d)} (h : j ∉ s) :
    bits (insert j s) = flip (fun i => decide (i=j)) (bits s) := by
  funext i
  by_cases hi : i = j
  · subst i; simp [bits,flip,h]
  simp [bits,flip,hi]

def parities (z : BitString n → BitString d) : Pool n := Set.range (fun a => parity a ∘ z)

def line (z : BitString n → BitString d) (c : BitString d) : Pool n :=
  {f | ∃ a, sign a c = 1 ∧ parity a ∘ z = f}

lemma line_sub (z : BitString n → BitString d) (c) : line z c ⊆ parities z :=
  fun _ ⟨a,_,ha⟩ => ⟨a,ha⟩

lemma test_sub (z : BitString n → BitString d) (a) : point z a ⊆ parities z :=
  Set.singleton_subset_iff.mpr ⟨a,rfl⟩

lemma test_line (z : BitString n → BitString d) {a c} (h : sign a c = 1) :
    point z a ⊆ line z c := Set.singleton_subset_iff.mpr ⟨a,h,rfl⟩

lemma line_collapse (z : BitString n → BitString d) (c : BitString d) (j) :
    line z c ⊆ parities (collapse c j ∘ z) := by
  rintro _ ⟨a,h,rfl⟩
  refine ⟨a,funext fun x => ?_⟩
  simp only [Function.comp_apply,collapse]
  split
  · exact parity_same h (z x)
  · rfl

lemma wires_le (z : BitString n → BitString d) : Set.range (wire z) ⊆ parities z := by
  rintro _ ⟨i,rfl⟩
  exact ⟨fun j => decide (j=i), funext fun x => parity_atom (z x) i⟩

variable (p : SubmodPrice n b) (T : Pool n) (z : BitString n → BitString d)

theorem parity_from_bits (hz : ∀ i, wire z i ∈ T) (s : Finset (Fin d)) :
    p.singleGain T (parity (bits s) ∘ z) ≤ (1 + 4*s.card)*b := by
  induction s using Finset.induction_on with
  | empty =>
    have he : parity (bits (∅ : Finset (Fin d))) ∘ z = fun _ => false := by
      funext x
      norm_num [parity, bits, sign]
    simpa [he] using (show p.singleGain T (parity (bits (∅ : Finset (Fin d))) ∘ z) ≤ b
      from he.symm ▸ p.gain_const T false)
  | @insert j s h ih =>
    have he : parity (bits (insert j s)) ∘ z =
        fun x => wire z j x ^^ (parity (bits s) ∘ z) x := by
      funext x
      simp only [Function.comp_apply,bits_step h, parity_flip,parity_atom,wire]
    rw [he, card_insert_of_notMem h]
    refine (p.gain_xor T _ _).trans ?_
    rw [p.gain_of_mem T (hz j)]
    linarith only [ih]

theorem parity_single (hz : ∀ i, wire z i ∈ T) (a : BitString d) :
    p.singleGain T (parity a ∘ z) ≤ (1 + 4*d)*b := by
  let s := univ.filter fun i => a i = true
  have he : bits s = a := by ext i; simp [bits,s]
  have hc : s.card ≤ d := by simpa using card_le_univ s
  rw [← he]
  exact (parity_from_bits p T z hz s).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _))

theorem collect {c : ℕ} (h : ∀ a, p.singleGain T (parity a ∘ z) ≤ c) :
    p.gain T (parities z) ≤ 2^d*c := by
  have he := p.gain_wires T (fun a => parity a ∘ z) univ (r := c) (fun a _ => h a)
  simpa [parities, BitString] using he

theorem collect_bound (hz : ∀ i, wire z i ∈ T) :
    p.gain T (parities z) ≤ 2^d*((1+4*d)*b) :=
  collect p T z (parity_single p T z hz)

theorem collect_outside {a c : BitString d} (h : sign a c = -1)
    (ha : parity a ∘ z ∈ T) (hc : line z c ⊆ T) :
    p.gain T (parities z) ≤ 2^d*(4*b) := by
  apply collect
  intro e
  rcases sign_cases e c with he | he
  · rw [p.gain_of_mem T (hc ⟨e,he,rfl⟩)]
    exact Nat.zero_le _
  have hs : sign (flip a e) c = 1 := by
    rw [sign_comm, sign_flip, sign_comm c a, sign_comm c e, h,he]
    norm_num
  have hm := p.gain_xor T (parity a ∘ z) (parity (flip a e) ∘ z)
  rw [p.gain_of_mem T ha, p.gain_of_mem T (hc ⟨_,hs,rfl⟩), zero_add, zero_add] at hm
  simpa only [Function.comp_def,parity_cancel] using hm

end QGCT.Contextual
