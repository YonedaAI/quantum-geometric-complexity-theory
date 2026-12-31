module

public import QGCT.Quantum.ParityBlocks

/-!
# Independent recovery from each offset of the chain
-/

@[expose] public section

noncomputable section

open Finset

namespace QGCT.Quantum.Parity

open Equiv Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.BooleanSemantics QGCT.Quantum.Echo

variable {n k t h d : ℕ} {x y : BitString n}

open scoped Classical

variable {J : Type} {f : BooleanFunction n} {T : Test f J}
    {i j : J} {a b : J → Bool} {S : Finset J}

variable [NeZero n]

def sample (T : Test f J) (S : Finset J) (t : ℕ) :=
  S.image fun i => gate n ((early T i).val+t)

lemma Blocks.disjoint (p : Blocks T d S) {s : ℕ} (hs : s < d) (ht : t < d)
    (hn : s ≠ t) : Disjoint (sample T S s) (sample T S t) := by
  apply disjoint_left.mpr
  intro g h₁ h₂
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
  obtain ⟨j,hj,h⟩ := mem_image.mp h₂
  have he := gate_position ((p.1 j hj).inside ht) ((p.1 i hi).inside hs) h
  rcases lt_trichotomy (early T i).val (early T j).val with e|e|e
  · have := p.2 _ hi _ hj e
    omega
  · omega
  have := p.2 _ hj _ hi e
  omega

theorem Blocks.recover (p : Blocks T d S) (ht : t < d)
    (hp : Pulse.Paired T) (hr : Function.Injective T.right)
    (hs : ∀ j ∉ S, a j = b j)
    (he : ∀ g ∈ sample T S t,
      T.signal (circuit n) g a = T.signal (circuit n) g b) : a = b := by
  by_contra hn
  have hf : (S.filter fun j => a j ≠ b j).Nonempty := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    exact ⟨j,mem_filter.mpr ⟨by_contra fun h => hj (hs _ h),hj⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image _ (fun i => (early T i).val) hf
  obtain ⟨hi',hn'⟩ := mem_filter.mp hi
  have hu := (p.1 i hi').inside ht
  have hz := he _ (mem_image_of_mem _ hi')
  unfold Test.signal at hz
  rw [gate_read _ hu,gate_read _ hu] at hz
  exact scan_detect hu (early T i) (by omega) (early_change hp hn')
    (p.before hp hr hi' ht hs (fun j hj h => hm j (mem_filter.mpr ⟨hj,h⟩))) hz

end QGCT.Quantum.Parity
