module

public import QGCT.Consistency.AccountTape

/-!
# Adaptive composition of full-input preprocessors

An unrestricted controller may call fresh machines on the original
input. The complete list of earlier answers can determine the next
machine and its output decoding. At each node an upper bound is
required on continuation costs. They are never summed across
different branches.

The three parameters count negative-label bits, per-boundary
allowance and total sequential price.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency.Stack

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {x y z : Word}

open QGCT.Catalog.Split QGCT.Consistency.Frame QGCT.Consistency.Locks

variable {K h r t T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {G : Word → BitString K}

open QGCT.Consistency.Messages


variable {w : Word} {L : Word → Word} {F : Word → Word → Word} {c s v u q' : ℕ}

def bind (L : Word → Word) (F : Word → Word → Word) (x : Word) := F (L x) x

theorem number_bind (H : Numbered L n b) (J : ∀ a, Numbered (F a) n c) :
    Numbered (bind L F) n (b+c) := by
  obtain ⟨l,hl⟩ := H
  choose f hf using J
  refine ⟨fun x => Fin.append (l x) (f (L x) x),?_⟩
  intro x hx y hy he
  obtain ⟨hu,hv⟩ := append_inj he
  have hh := hl _ hx _ hy hu
  rw [hh] at hv
  rw [bind,bind,hh]
  exact hf _ _ hx _ hy hv

def Account.follow (C : Account L w d p b t) (D : ∀ a, Account (F a) w d p c s) :
    Account (bind L F) w d p (b+c) (t+s) where
  report a i := C.report a i ++ (D (L (entry w p i i))).report a i
  bound i := by
    apply le_trans _ (Nat.add_le_add (C.bound i) ((D (L (entry w p i i))).bound i))
    rw [← sum_add_distrib]
    exact sum_le_sum fun a _ => by rw [List.length_append]; omega
  agree a i j x y hs he := by
    simp only [List.append_assoc] at he
    obtain ⟨ht,hi,h₁,h₂⟩ := C.agree a _ _ _ _ hs he
    rw [hi] at ht
    obtain ⟨hxy,hf,h₃,h₄⟩ := (D (L (entry w p j j))).agree a i j x y hs ht
    simp only [Same,Twins,bind,h₁,h₂,hi]
    exact ⟨hxy,hf,h₃,h₄⟩

def Account.weaken (C : Account L w d p b t) (hb : b ≤ c) (ht : t ≤ s) :
    Account L w d p c s where
  report := C.report
  bound i := (sum_le_sum (fun _ _ => Nat.sub_le_sub_left hb _)).trans ((C.bound i).trans ht)
  agree := C.agree

theorem numbered_widen (H : Numbered L n b) (hb : b ≤ c) : Numbered L n c := by
  obtain ⟨g,hg⟩ := H
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hb
  exact ⟨fun x => Fin.append (g x) (fun _ : Fin j => false),
    fun _ hx _ hy he => hg _ hx _ hy (append_inj he).1⟩

inductive Adaptive (n : ℕ) : (Word → Word) → ℕ → ℕ → ℕ → Prop where
  | fixed (y : Word) : Adaptive n (fun _ => y) 0 0 0
  | read {L : Word → Word} {K b t : ℕ} (H : Messages.Cheap L n K b t) : Adaptive n L b (b+K+2) t
  | follow {L : Word → Word} {F : Word → Word → Word} {b c u v t s : ℕ}
      (first : Adaptive n L b u t) (thenRead : ∀ a, Adaptive n (F a) c v s) :
      Adaptive n (bind L F) (b+c) (u+v) (t+s)
  | weaken {L : Word → Word} {b c u v t s : ℕ}
      (H : Adaptive n L b u t) (hb : b ≤ c) (hu : u ≤ v) (ht : t ≤ s) :
      Adaptive n L c v s

theorem Adaptive.numbered (H : Adaptive n L b u t) : Numbered L n b := by
  induction H with
  | fixed y => exact ⟨fun _ _ => false,fun _ _ _ _ _ => rfl⟩
  | read H => exact H.1
  | follow _ _ ih ij => exact number_bind ih ij
  | weaken _ hb _ _ ih => exact numbered_widen ih hb

theorem Adaptive.receipt (H : Adaptive n L b u t) (he : w.length + span d p = n)
    (hd : ∀ i : Name d, entry w p i i ∉ Prefix.sat.language) :
    Nonempty (Account L w d p u t) := by
  induction H with
  | fixed y => exact ⟨fun _ _ => [],fun _ => by simp,
      fun _ _ _ _ _ _ he => ⟨by simpa using he,rfl,rfl,rfl⟩⟩
  | read H => exact account H he hd
  | follow _ _ ih ij =>
    obtain ⟨C⟩ := ih
    exact ⟨C.follow (fun a => Classical.choice (ij a))⟩
  | weaken _ _ hu ht ih =>
    obtain ⟨C⟩ := ih
    exact ⟨C.weaken hu ht⟩

theorem Adaptive.map (H : Adaptive n L b u t) (D : Word → Word) :
    Adaptive n (fun x => D (L x)) b u t :=
  H.follow (F := fun a _ => D a) (fun _ => .fixed _)

theorem Adaptive.ceiling (H : Adaptive n L b u t) (he : w.length + span d p = n)
    (hd : ∀ i : Name d, entry w p i i ∉ Prefix.sat.language) (ht : t < 8*(h*(h+1))) :
    Ceiling L w d p (h+u) := by
  obtain ⟨C⟩ := H.receipt he hd
  exact C.ceiling ht

end QGCT.Consistency.Stack
