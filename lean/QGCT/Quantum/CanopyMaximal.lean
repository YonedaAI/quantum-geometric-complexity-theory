module

public import QGCT.Quantum.CanopyRetire

/-!
# A common cap for up to six labels
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {ρ n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}

def closed (D : Frame C A π) (P ρ : ℕ) (X : Finset (Fin n))
    (Y : Finset (Fin C.size)) : Prop :=
  ∀ X' Y' Z' H' z', D.Census P ρ X' Y' Z' H' z' → Disjoint X X' → Disjoint Y Y' → H' = ∅

lemma retire_pins (hx : X ⊆ D.active) (hr : S ⊆ A \ D.active) (hq : T ⊆ X) :
    S ∪ T ⊆ A \ (D.retire X z).active ∧
    ∀ x, Fixed x (D.retire X z).z (S ∪ T) → Fixed x D.z S ∧ Fixed x z T := by
  constructor
  · intro i hi
    rcases mem_union.mp hi with h|h
    · obtain ⟨ha,hn⟩ := mem_sdiff.mp (hr h)
      exact mem_sdiff.mpr ⟨ha,fun u => hn (mem_sdiff.mp u).1⟩
    exact mem_sdiff.mpr ⟨D.sub (hx (hq h)),fun u => (mem_sdiff.mp u).2 (hq h)⟩
  exact fun _ h => ⟨fun i hi => (h _ (mem_union_left _ hi)).trans
    (D.retire_old _ _ (mem_sdiff.mp (hr hi)).2),
    fun i hi => (h _ (mem_union_right _ hi)).trans (D.retire_new hx _ (hq hi))⟩

lemma Batch.census (a : D.Batch k X Y Z H z) (hp : k ≤ 2*P) (hρ : 2 ≤ ρ) : D.Census P ρ X Y Z H z := by
  refine ⟨a.active,by linarith only [Nat.mul_le_mul_left ρ a.gain,Nat.mul_le_mul_right X.card hρ],empty_subset _,a.charged,a.dead,a.paid,
    by simp,a.work,a.out,a.closes,?_⟩
  intro g hg
  obtain ⟨R,Q,f,hr,hc,hq,ht,ho,hl,hp',hf⟩ := a.edits _ hg
  obtain ⟨hs,hu⟩ := retire_pins (z:=z) a.active hr hq
  exact ⟨R ∪ Q,∅,f,hs,(card_union_le _ _).trans (by omega),le_rfl,by simp,ho,hl,hp',
    fun x px h _ => hf x px (hu x h).1 (hu x h).2⟩

lemma closed.sealed (a : D.closed P ρ X Y) (hp : k ≤ 2*P) (hρ : 2 ≤ ρ) : D.sealed k X Y :=
  fun _ _ _ _ _ h => a _ _ _ _ _ (h.census hp hρ)

theorem maximal_census (D : Frame C A π) (P : ℕ) (hρ : 2 ≤ ρ) :
    ∃ X Y Z H z, D.Census P ρ X Y Z H z ∧ D.closed P ρ X Y := by
  let F := D.mass.powerset.filter fun H => ∃ X Y Z z, D.Census P ρ X Y Z H z
  have mem {X Y Z H z} (h : D.Census P ρ X Y Z H z) : H ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (h.batch.paid.trans h.batch.charged),X,Y,Z,z,h⟩
  have empty : D.Batch P ∅ ∅ ∅ ∅ D.z := by constructor <;> simp
  obtain ⟨H,hH,ht⟩ := exists_max_image F Finset.card ⟨_,mem (empty.census (P:=P) (by omega) hρ)⟩
  obtain ⟨X,Y,Z,z,h⟩ := (mem_filter.mp hH).2
  refine ⟨X,Y,Z,H,z,h,?_⟩
  intro X' Y' Z' H' z' h' hx hd
  obtain ⟨v,hv⟩ := h.combine h' hx hd
  have := ht _ (mem hv)
  rw [card_union_of_disjoint (hd.mono h.batch.paid h'.batch.paid)] at this
  exact card_eq_zero.mp (by omega)

theorem closed.cap (a : D.closed P ρ X Y) (ha : T ⊆ D.active)
    (hx : Disjoint X T) (ht : T.card ≤ 6) (hr : T.card ≤ ρ) (b : Bool) :
    (D.paid (2*P) Y T b).card ≤ 3*T.card := by
  by_contra! hn
  let F := D.paid (2*P) Y T b
  have hf : D.Census P ρ T F ∅ F (fun _ => b) := by
    refine ⟨ha,by unfold F;linarith only [Nat.mul_le_mul_left ρ hn,hr],empty_subset _,filter_subset _ _,empty_subset _,le_rfl,
      by simp,by omega,notMem_empty _,by simp,?_⟩
    intro g hg
    have hg' := (mem_sdiff.mp hg).1
    obtain ⟨f,hl,hd,R,hr,hc,he⟩ := (mem_filter.mp hg').2.2
    obtain ⟨hs,hu⟩ := retire_pins (z:=fun _ => b) ha hr (le_refl T)
    refine ⟨R ∪ T,∅,f,hs,(card_union_le _ _).trans (by omega),le_rfl,by simp,hl.ordinary,
      fun _ => hl,?_,fun x px h _ => he x px (hu x h).1 (hu x h).2⟩
    intro q hq
    have hp := D.prior _ _ (hd hq)
    exact ⟨hp.1,hp.2,notMem_empty _,g,hg',hd hq⟩
  have hy := a _ _ _ _ _ hf hx (disjoint_left.mpr fun _ h f => (mem_filter.mp f).2.1 h)
  change 3*T.card < F.card at hn
  rw [hy,card_empty] at hn
  omega

end Frame
end QGCT.Quantum.Residual
