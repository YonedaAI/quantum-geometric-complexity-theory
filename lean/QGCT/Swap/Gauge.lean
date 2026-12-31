module

public import QGCT.Swap.Signed

/-!
# One arbitrary shared bit per suffix and a robust half-degree lower bound
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
open Module Finset

namespace QGCT.Swap

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open Turing.MultiTapeTM QGCT.Prefix QGCT.Deletion QGCT.Consistency
open QGCT.Catalog.Split (atom atom_length concat eval_atom)
open QGCT.Catalog.Split.Parity
open QGCT.Cycles.CloudGeometry
open QGCT.Consistency.Width (Regular Aligned Step Adjacent Breach Calibrated)
open QGCT.Triples (Window At)
variable {d n k r : ℕ} {f : Word → Bool} {F : Set Word} {x y z : Word}
local notation "liftName" => QGCT.Triples.address

open PolynomialPanel
variable {v : BitString d} {g : Word → Bool} {b : Bool}

def Pattern (f : Word → Bool) (v : BitString d) :=
  ∃ b, f (word v 1) = b ∧ f (word v 2) = (bitParity v ^^ b) ∧ f (word v 4) = !b

def collisions (f : Word → Bool) (d : ℕ) :=
  univ.filter fun v : BitString d => ∃ a b, Pair f v a b

def Cost (f : Word → Bool) (d k : ℕ) :=
  ∃ g, Threshold g (length d) k ∧
    ∀ v : BitString d, ∃ b, ∀ i, lane i → g (word v i) = (f (word v i) ^^ b)

theorem plain (h : Threshold f (length d) k) : Cost f d k :=
  ⟨f,h,fun _ => ⟨false,fun _ _ => by simp⟩⟩

theorem common (h : Threshold (fun x => f x ^^ g (x.drop 24)) (length d) k) : Cost f d k := by
  refine ⟨_,h,fun v => ?_⟩
  obtain ⟨s,he⟩ := location v
  refine ⟨g s,fun i hi => ?_⟩
  have hu : i ≤ 4 := by unfold lane at hi; omega
  simp only [he i hu,List.drop_left' (Triples.Front.bits_length _)]

theorem valid (hd : 0 < d) : v ∉ collisions f d ↔ Pattern f v := by
  have h₁ := low v
  have h₂ := middle hd v
  have h₄ := high hd v
  constructor
  · intro hn
    have hm (a : Move) (b : Bool) (hp : Pair f v a b) : False :=
      hn (mem_filter.mpr ⟨mem_univ _,a,b,hp⟩)
    have hh : f (word v 4) ≠ f (word v 1) :=
      fun he => hm .across _ ⟨h₄,h₁,he,rfl⟩
    refine ⟨_,rfl,?_,Bool.eq_not_of_ne hh⟩
    by_cases he : bitParity v = true
    · have ht : f (word v 2) ≠ f (word v 1) :=
        fun ha => hm .lower _ ⟨h₂.mpr he,h₁,ha,rfl⟩
      simpa [he] using Bool.eq_not_of_ne ht
    have ht : f (word v 2) ≠ f (word v 4) :=
      fun ha => hm .higher _ ⟨h₄,mt h₂.mp he,rfl,ha⟩
    simpa [Bool.eq_false_iff.mpr he,Bool.eq_not_of_ne hh] using Bool.eq_not_of_ne ht
  rintro ⟨b,hl,hm,hh⟩ he
  obtain ⟨a,c,hp,hn,he,hf⟩ := (mem_filter.mp he).2
  have ht := he.trans hf.symm
  cases a <;> simp only [pos,neg,hl,hm,hh,h₂] at hp hn ht
  · simp [hp] at ht
  · simp [Bool.eq_false_iff.mpr hn] at ht
  simp at ht

theorem Pattern.toggle (h : Pattern f v)
    (hb : ∀ i, lane i → g (word v i) = (f (word v i) ^^ b)) : Pattern g v := by
  obtain ⟨c,h₁,h₂,h₄⟩ := h
  refine ⟨c ^^ b,(hb 1 (.inl rfl)).trans (by rw [h₁]),?_,?_⟩
  · rw [hb 2 (.inr (.inl rfl)),h₂,Bool.xor_assoc]
  rw [hb 4 (.inr (.inr rfl)),h₄]
  cases c <;> cases b <;> decide

theorem Pattern.exact {G : Word → ℝ} (hd : 0 < d) (h : Pattern f v)
    (hg : ∀ x : Word, x.length = length d → Signs (G x) (f x)) :
    predict G (word v 1) = bitParity v := by
  obtain ⟨b,h₁,h₂,h₄⟩ := h
  rw [predict,product,restrict_word v (.inr (.inl rfl)),restrict_word v (.inr (.inr rfl)),
    restrict_word v (.inl rfl)]
  exact signs (p:=b) (by rw [← h₁];exact hg _ (word_length hd _ (.inl rfl)))
    (by rw [← h₂];exact hg _ (word_length hd _ (.inr (.inl rfl))))
    (by rw [← h₄];exact hg _ (word_length hd _ (.inr (.inr rfl))))

theorem many (h : Cost f d k) (hk : k+(k-1)+2*r < d) :
    (ball d r).card ≤ (collisions f d).card := by
  have hd : 0 < d := by omega
  obtain ⟨g,ht,hg⟩ := h
  obtain ⟨G,hG,hs⟩ := strict ht
  refine (mistake_bound (word_layout hd 1) (fun v => word_length hd v (.inl rfl))
    (prediction (enclosing d) hG) hk false).trans (card_le_card ?_)
  intro v hv
  by_contra he
  obtain ⟨b,hb⟩ := hg v
  exact (mem_filter.mp hv).2 (by simpa using (((valid hd).mp he).toggle hb).exact hd hs)

theorem required (h : Cost f d k) (hd : 0 < d) (hf : ∀ v : BitString d, Pattern f v) :
    d < 2*k := by
  by_contra! hn
  have hl := many (r:=0) h (by omega)
  have hu : (∅ : Finset (Fin d)) ∈ ball d 0 := by simp [ball]
  obtain ⟨v,hv⟩ := card_pos.mp ((card_pos.mpr ⟨_,hu⟩).trans_le hl)
  exact (valid hd).mpr (hf v) hv
end QGCT.Swap
