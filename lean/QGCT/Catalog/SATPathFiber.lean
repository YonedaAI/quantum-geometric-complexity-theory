module

public import QGCT.Catalog.SATPathClass
public import QGCT.Catalog.SATWitnessBias

/-!
# Positive inner-product instances with one nondeterministic transcript

A chosen accepting transcript need not be canonical among all runs
on a word. Its fiber is contained in an accepting rectangle. The
Hadamard inequality bounds the size of the entire rectangle.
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

namespace Paths

open Trail

variable {N : MultiTapeNTM k Bool Q} {x y z : List Bool}
  {a a' : Cfg k Bool Q x} {b' : Cfg k Bool Q y} {c : Cfg k Bool Q z}
  {l u v : List (MultiTapeTM k Bool Q)} {e : Bool}

open Parity

variable {q : ℕ}

abbrev Yes (d : ℕ) := {z : Point d // Parity.target z = true}

theorem yes_count (hd : 2 ≤ d) : 2^(2*d-2) ≤ Fintype.card (Yes d) := by
  have hh := Witness.many hd
  simp only [Witness.yes,sum_boole,population_eq] at hh
  rw [Fintype.card_subtype]
  have hu : 2^d * 2^d ≤ 4*#{z : Point d | Parity.target z = true} := by exact_mod_cast hh
  rw [← pow_add,← two_mul] at hu
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [show 4 = 2^2 by decide,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ 2*d)]
  exact hu

theorem all_true {A : Finset (Point d)} (hA : Witness.Rect A)
    (h : ∀ z ∈ A, Parity.target z = true) : A.card ≤ 2^d := by
  have hb : (∑ z ∈ A, Witness.sign z)^2 ≤ (A.card : ℝ)*2^d :=
    bias (v := true) hA (fun _ _ => rfl)
  have he (z) (hz : z ∈ A) : Witness.sign z = 1 := by rw [Witness.sign_eq,h _ hz]; rfl
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one,pow_two] at hb
  by_cases hc : A.card = 0
  · rw [hc]; exact Nat.zero_le _
  have hp : (0:ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hc
  exact_mod_cast le_of_mul_le_mul_left hb hp

theorem small {F : Finset (Yes d)}
    (h : ∀ x ∈ F, ∀ y ∈ F, Parity.target (x.val.1,y.val.2) = true) : F.card ≤ 2^d := by
  let A := F.image (fun x => x.val.1)
  let B := F.image (fun x => x.val.2)
  have hr : Witness.Rect (A ×ˢ B) :=
    fun _ hx _ hy => mem_product.mpr ⟨(mem_product.mp hx).1,(mem_product.mp hy).2⟩
  have ht : ∀ z ∈ A ×ˢ B, Parity.target z = true := by
    rintro ⟨a,b⟩ hz
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨x,hx,he⟩ := mem_image.mp ha
    obtain ⟨y,hy,hf⟩ := mem_image.mp hb
    change x.val.1 = a at he
    change y.val.2 = b at hf
    subst a b
    exact h x hx y hy
  refine le_trans ?_ (all_true hr ht)
  exact card_le_card_of_injOn Subtype.val
    (fun _ hx => mem_product.mpr ⟨mem_image_of_mem _ hx,mem_image_of_mem _ hx⟩)
    Subtype.val_injective.injOn

theorem augment {α β : Type} [Fintype α] (f : α → β)
    (h : ∀ y, #{x | f x = y} ≤ 2^d) :
    ∃ u : α → BitString d, Function.Injective (fun x => (u x,f x)) := by
  have hh (y : β) : Nonempty ({x // f x = y} ↪ BitString d) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_subtype,BitString.card]
    exact h y
  let e (y) := (hh y).some
  refine ⟨fun x => e (f x) ⟨x,rfl⟩,?_⟩
  intro x y he
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  have he' : e (f y) ⟨x,h₂⟩ = e (f y) ⟨y,rfl⟩ := by
    exact (show e (f y) ⟨x,h₂⟩ = e (f x) ⟨x,rfl⟩ by
      generalize f y = a at h₂ ⊢
      subst a
      rfl).trans h₁
  exact congrArg Subtype.val ((e _).injective he')


end Paths

end QGCT.Catalog.Split
