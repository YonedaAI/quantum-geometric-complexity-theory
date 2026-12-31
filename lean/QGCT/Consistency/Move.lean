module

public import QGCT.Consistency.Pulse

/-!
# An unrestricted choice among three positions for the tag

At least one of the prefix, suffix and inter-coordinate gap
has room for the entire tag. At fixed data bits the corresponding
preceding formula is always common across tag choices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical

namespace QGCT.Consistency

open Cslib Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open _root_.Turing _root_.Turing.MultiTapeTM Finset
open QGCT.Prefix hiding entry
open QGCT.Deletion hiding block

variable {d p q m n b k j : ℕ} {F G : Set Word} {x y z : Word}

variable {A B C : Clause ℕ} {φ ψ ρ : Formula} {a b' : Term}

open QGCT.Catalog.Split QGCT.Consistency.Frame

namespace Locks

variable {r h T S : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q}
  {f : Word → Bool} {u v : BitString r} {i l : Name d}

namespace Window

variable {t : ℕ} {e : Bool}

open Cslib.Circuits Cslib.Circuits.Boolean Filter


def Host (X Y Z : BitString r → Word) :=
  ∀ (x z : Word) (P R : Assignment → Prop), Plain x P → Plain z R →
    Tagged (fun u => X u ++ x ++ Y u ++ z ++ Z u) (fun τ => P τ ∧ R τ)

theorem roomy (hm : 25+extent r ≤ m) :
    ∃ X : BitString r → Word, (∀ u, (X u).length = m) ∧ Tagged X (fun _ => True) := by
  obtain ⟨x,hx,h⟩ := blank (m := m - extent r) (by omega)
  refine ⟨fun u => code u ++ x,fun u => ?_,((Tagged.insert r).append h).congr (by simp)⟩
  rw [List.length_append,code_size]
  omega

theorem move (hp : 25 ≤ p) (hq : 25 ≤ q) (hd : Long d)
    (hm : 67 + 3*extent r ≤ p+d+q) :
    ∃ (X Y Z : BitString r → Word) (s : ℕ),
      (∀ u, (X u).length = p) ∧ (∀ u, (Y u).length+s = d) ∧
      (∀ u, (Z u).length = q) ∧ Host X Y Z ∧ Long s := by
  by_cases hl : 25+extent r ≤ p
  · obtain ⟨X,hx,h⟩ := roomy hl
    obtain ⟨b,hb,g⟩ := blank hq
    refine ⟨X,fun _ => [],fun _ => b,d,hx,by simp,fun _ => hb,?_,hd⟩
    intro x z P R ha hz
    simp only [List.append_nil]
    exact (((h.append ha).append hz).append g).congr (by simp)
  obtain ⟨a,ha,g⟩ := blank hp
  by_cases hr : 25+extent r ≤ q
  · obtain ⟨Z,hz,h⟩ := roomy hr
    refine ⟨fun _ => a,fun _ => [],Z,d,fun _ => ha,by simp,hz,?_,hd⟩
    intro x z P R hx hb
    simp only [List.append_nil]
    exact (h.prepend ((Plain.append g hx).append hb)).congr (by simp)
  obtain ⟨b,hb,h⟩ := blank hq
  refine ⟨fun _ => a,code,fun _ => b,d-extent r,fun _ => ha,fun u => ?_,fun _ => hb,
    ?_,by unfold Long; omega⟩
  · rw [code_size]
    omega
  intro x z P R hx hz
  exact ((((Tagged.insert r).prepend (Plain.append g hx)).append hz).append h).congr (by simp)

variable {i : ℕ}

theorem wide (hd : Long (j-i)) (hm : 76+3*extent r ≤ m)
    (hi : 32 ≤ i) (hl : i < j) (hj : j+27 ≤ m) :
    Nonempty (Square r i j m) := by
  obtain ⟨X,Y,Z,s,hx,hy,hz,host,hs⟩ := move (p := i-7) (q := m-j-2) (r := r)
    (by omega) (by omega) hd (by omega)
  obtain ⟨y,P,hg,hP,h⟩ := long hs
  apply prepare (fun u => X u ++ head) (fun u => y ++ Y u ++ head)
    (fun u => tail 0 ++ Z u) false
  · intro u
    rw [List.length_append,hx,head_length]
    omega
  · intro u
    rw [List.length_append,List.length_append,head_length]
    have := hy u
    omega
  · intro u
    rw [List.length_append,hz,tail_length]
    omega
  intro a b
  refine ⟨fun τ => (τ 0 = a ∧ P τ) ∧ τ 0 = b,?_,?_,?_⟩
  · simpa only [fill,List.append_assoc,List.cons_append] using
      host _ _ _ _ (h a) (first_bit 0 b)
  · rintro τ ⟨⟨ha,_⟩,hb⟩
    simp [←ha,←hb]
  · intro hab
    have he : a = b := by cases a <;> cases b <;> simp_all
    let σ : Assignment := fun i => if i = 0 then a else false
    refine ⟨σ,fun τ ht => ⟨⟨ht 0 (by decide),hP τ (ht 1 (by decide))⟩,?_⟩⟩
    rw [←he]
    exact ht 0 (by decide)

theorem squares (hm : 254+3*extent r ≤ m) (hi : 34 ≤ i) (hl : i < j) (hj : j+37 ≤ m) :
    Nonempty (Square r i j m) := by
  by_cases hd : Long (j-i)
  · exact wide hd (by omega) (by omega) hl (by omega)
  unfold Long at hd
  exact short (small (by omega) (by omega)) (by omega) hi hl hj (by omega)

end Window

end Locks

end QGCT.Consistency
