module

public import QGCT.Coverage.Closure

/-!
# A shared affine prefix test

Adding one coordinate either keeps the previous affine function or
adds the new coordinate by XOR. Tracking the probability of having
left the collection avoids charging the whole prefix at each level.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators
open Cslib Finset

namespace QGCT.Coverage

variable {n : ℕ}

def up (f : Fn n) : Fn (n+1) := fun x => f (Fin.tail x)

def pull (A : Pool (n+1)) : Pool n := {f | up f ∈ A}

def affine : ∀ n, BitString (n + 1) → Fn n
  | 0, s => fun _ => s 0
  | n+1, s => fun x => (s 0 && x 0) ^^ affine n (Fin.tail s) (Fin.tail x)

lemma affine_step (s : BitString (n+1)) (b : Bool) :
    affine (n+1) (Fin.cons b s) =
      if b then plus (up (affine n s)) (coord 0) else up (affine n s) := by
  funext x
  cases b <;> simp [affine, plus, up, coord, Bool.xor_comm]

lemma affine_const (n : ℕ) (b : Bool) : ∃ s, affine n s = fun _ => b := by
  induction n with
  | zero => exact ⟨fun _ => b, rfl⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨Fin.cons false s, by rw [affine_step, hs]; rfl⟩

lemma affine_coord (i : Fin n) : ∃ s, affine n s = coord i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      obtain ⟨s, hs⟩ := affine_const n false
      refine ⟨Fin.cons true s, ?_⟩
      rw [affine_step, hs]
      funext x
      simp [plus, up]
    | succ j =>
      obtain ⟨s, hs⟩ := ih j
      exact ⟨Fin.cons false s, by rw [affine_step, hs]; rfl⟩

def bitPlus (a b : BitString n) : BitString n := fun i => a i ^^ b i

lemma affine_plus (a b : BitString (n+1)) :
    affine n (bitPlus a b) = plus (affine n a) (affine n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he : Fin.tail (bitPlus a b) = bitPlus (Fin.tail a) (Fin.tail b) := rfl
    funext x
    rw [affine, he, ih]
    simp only [plus, affine, bitPlus]
    cases a 0 <;> cases b 0 <;> cases x 0 <;>
      cases affine n (Fin.tail a) (Fin.tail x) <;>
      cases affine n (Fin.tail b) (Fin.tail x) <;> rfl

lemma bitPlus_cancel (a b : BitString n) : bitPlus (bitPlus a b) b = a := by
  funext i
  simp [bitPlus]

def bitShift (a : BitString n) : Equiv.Perm (BitString n) :=
  ⟨fun b => bitPlus b a, fun b => bitPlus b a, fun b => bitPlus_cancel b a,
    fun b => bitPlus_cancel b a⟩

def affineGap (A : Pool n) : ℝ := 𝔼 s, gap A (affine n s)

lemma affine_bound (A : Pool n) {t : Fn n} (h : ∃ s, affine n s = t) :
    gap A t ≤ 2 * affineGap A := by
  obtain ⟨s, rfl⟩ := h
  have ht (b : BitString (n+1)) :
      gap A (affine n s) ≤ gap A (affine n (bitPlus b s)) + gap A (affine n b) := by
    have hu := gap_subadd A (affine n (bitPlus b s)) (affine n b)
    rw [affine_plus, plus_comm (affine n b) _, plus_cancel] at hu
    rw [affine_plus, plus_comm (affine n b) _]
    exact hu
  have he := le_expect univ_nonempty (fun b _ => ht b)
  have heq : (𝔼 b, gap A (affine n (bitPlus b s))) = affineGap A :=
    Fintype.expect_equiv (bitShift s) _ _ fun _ => rfl
  rw [expect_add_distrib, heq] at he
  rw [two_mul]
  exact he

theorem middle_test {A : Pool n} (h : 1/2 ≤ density A) (h' : density A ≤ 3/4) :
    1/512 < productGap A ∨ 1/32 < affineGap A := by
  obtain hp | ht | ⟨i, hi⟩ := middle_density h h'
  · exact Or.inl hp
  · exact Or.inr (by linarith only [ht, affine_bound A (affine_const n true)])
  · exact Or.inr (by linarith only [hi, affine_bound A (affine_coord i)])

def affineMiss (A : Pool n) := 𝔼 s, miss A (affine n s)
def affineTest (A : Pool n) := 𝔼 s, 𝔼 g, event A g (affine n s) (plus g (affine n s))
def prefixTest (A : Pool (n+1)) := 𝔼 s, event A (up (affine n s)) (coord 0)
  (plus (up (affine n s)) (coord 0))

lemma affineGap_le (A : Pool n) : affineGap A ≤ affineMiss A + affineTest A := by
  unfold affineGap affineMiss affineTest
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => gap_le _ _

lemma average_cons (f : BitString (n+1) → ℝ) :
    (𝔼 b, f b) = ((𝔼 s, f (Fin.cons true s)) + (𝔼 s, f (Fin.cons false s))) / 2 := by
  have h : (𝔼 b : Bool × BitString n, f (Fin.cons b.1 b.2)) = 𝔼 a, f a :=
    Fintype.expect_equiv (Fin.consEquiv fun _ => Bool) _ _ fun _ => rfl
  rw [← h, ← univ_product_univ, expect_product, Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
  simp

lemma prefix_bound (A : Pool (n+1)) (h : coord 0 ∈ A) :
    affineMiss A ≤ affineMiss (pull A) + prefixTest A / 2 := by
  unfold affineMiss prefixTest
  rw [average_cons]
  simp only [affine_step, ite_true, Bool.false_eq_true, ite_false]
  have he (s : BitString (n+1)) : miss (pull A) (affine n s) = miss A (up (affine n s)) := rfl
  have hs (f : Fn (n+1)) :
      miss A (plus f (coord 0)) ≤ miss A f + event A f (coord 0) (plus f (coord 0)) := by
    by_cases hf : f ∈ A <;> by_cases h' : plus f (coord 0) ∈ A <;>
      norm_num [miss, event, ind, h, hf, h']
  have hb := expect_le_expect (s := univ) (fun s _ => hs (up (affine n s)))
  simp only [he]
  rw [expect_add_distrib] at hb
  linarith only [hb]

end QGCT.Coverage
