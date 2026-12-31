module

public import QGCT.Consistency.Adjacent

/-!
# Placing the short fragments

The guard and verification pins go together on the longer side.
All remaining extra bits are neutral tautologies. Thus the left
and right margins at the chosen coordinates are absolute
constants even when the number of pins grows.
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


variable {i : ℕ}

def Surround (X Z : BitString r → Word) (σ : Assignment) :=
  ∀ (w : Word) (P : Assignment → Prop), Plain w P →
    Tagged (fun u => X u ++ w ++ Z u) (fun τ => Agrees τ σ ∧ P τ)

theorem surround (σ : Assignment) (hp : 25 ≤ p) (hq : 25 ≤ q)
    (h : 217 + 2*extent r ≤ p+q) :
    ∃ X Z : BitString r → Word, (∀ u, (X u).length = p) ∧ (∀ u, (Z u).length = q) ∧
      Surround X Z σ := by
  by_cases hl : 25+84+extent r ≤ p
  · obtain ⟨X,hx,h⟩ := tagged_fixed σ hl
    obtain ⟨z,hz,g⟩ := blank hq
    refine ⟨X,fun _ => z,hx,fun _ => hz,fun w P hw => ?_⟩
    exact ((h.append hw).append g).congr (by simp)
  obtain ⟨x,hx,g⟩ := blank hp
  obtain ⟨Z,hz,h⟩ := tagged_fixed σ (r := r) (m := q) (by omega)
  refine ⟨fun _ => x,Z,fun _ => hx,hz,fun w P hw => ?_⟩
  exact (h.prepend (Plain.append g hw)).congr (by simp [and_comm])

theorem short (hd : Small (j-i)) (hm : 254 + 2*extent r ≤ m)
    (hi : 34 ≤ i) (hl : i < j) (hj : j+37 ≤ m) (hg : j-i ≤ 16) :
    Nonempty (Square r i j m) := by
  obtain ⟨x,y,z,σ,e,h⟩ := hd
  obtain ⟨hx,hy,hz,hc⟩ := h
  obtain ⟨X,Z,hX,hZ,hs⟩ := surround (r := r) (p := i-x.length) (q := m-j-1-z.length) σ
    (by omega) (by omega) (by omega)
  apply prepare (fun u => X u ++ x) (fun _ => y) (fun u => z ++ Z u) e
  · intro u
    rw [List.length_append,hX]
    omega
  · intro u
    omega
  · intro u
    rw [List.length_append,hZ]
    omega
  intro a b
  let w := fill x y z a b
  have hh : Plain w (fun τ => CNF.eval τ (raw w) = true) :=
    ⟨_,closed (hc a b).1,fun _ => Iff.rfl⟩
  refine ⟨fun τ => Agrees τ σ ∧ CNF.eval τ (raw w) = true,?_,?_,?_⟩
  · simpa only [w,fill,List.append_assoc,List.cons_append] using hs w _ hh
  · exact fun τ ht => (Pattern.eval ⟨hx,hy,hz,hc⟩ a b τ ht.1).mp ht.2
  · intro he
    exact ⟨σ,fun τ ht => ⟨ht,(Pattern.eval ⟨hx,hy,hz,hc⟩ a b τ ht).mpr he⟩⟩

end Window

end Locks

end QGCT.Consistency
