module

public import QGCT.Quantum.SatEntropySwitch

/-!
# Independent choices on either side of the unread sign

The larger side holds the paired names and a payload. The smaller
side holds another payload. Both payload names have sizes above all
paired names and their sizes differ from one another.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Function Asymptotics
open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding Cslib.Complexity Cslib.Logic.PL
open QGCT.Quantum.SatRoute QGCT.Quantum.SatRobust
open scoped Classical

namespace QGCT.Quantum.SatEntropy

variable {d L M n i j k p q a b m r : ℕ} {F G : CNF ℕ}
variable {σ : Signature} {B : Interpretation σ Bool} {C : Circuit σ L 1}

def lone (a m : ℕ) (u : Key p) := assembly a m ((fun i : Fin 0 => i.elim0),u)

lemma lone_cost (a m : ℕ) (u : Key p) :
    (encCNF (lone a m u)).length = 8*p+19+(encCNF (padding a m)).length := by
  rw [lone,assembly_cost]
  simp

lemma lone_mem (u : Key p) (hv : 2 ≤ n) :
    n ∈ (lone a m u).vars ↔ n = value u := by
  rw [lone,name_mem hv]
  simp

lemma largeVars_unique (hd : 256*k < d) (z w : Label k d)
    (hs : ∀ v, 2 ≤ v → v ∈ (assembly a m z).vars → v ∈ (assembly a m w).vars) : z=w := by
  apply assembly_unique (a:=1) (m:=1) hd
  intro v hv
  by_cases hh : 2 ≤ v
  · rw [name_mem hh] at hv ⊢
    exact (name_mem hh).mp (hs v hh ((name_mem hh).mpr hv))
  have hl : v=0 ∨ v=1 := by omega
  rcases hl with rfl|rfl
  · exact CNF.mem_vars.mpr ⟨[(0,true)],row_mem.mpr (.inr (by simp [padding])),true,by simp⟩
  · exact CNF.mem_vars.mpr ⟨[(1,true)],row_mem.mpr (.inr (by simp [padding])),true,by simp⟩

lemma lone_fresh (hp : 256*k < p) (he : p ≠ d) (z : Label k d) (u : Key p) :
    value u ∉ (assembly a m z).vars := by
  intro h
  have hv := value_large (by omega : 1 ≤ p) u
  rcases (name_mem hv).mp h with ⟨i,hh⟩|hh
  · exact tail_disjoint hp ((z.1,u) : Label k p) i u hh
  exact he (value_len hh)

def Together (a m b r : ℕ) (z : Label k d × Key p) (x : BitString L) :=
  ∀ v, v ∈ SatRobust.support x ↔
    v ∈ (assembly a m z.1).vars ∨ v = 0 ∨ v ∈ (lone b r z.2).vars

lemma together_unique {z w : Label k d × Key p} {x y : BitString L}
    (hd : 256*k < d) (hp : 256*k < p) (he : p ≠ d)
    (hx : Together a m b r z x) (hy : Together a m b r w y)
    (h : SatRobust.support x ⊆ SatRobust.support y) : z=w := by
  apply Prod.ext
  · apply largeVars_unique (a:=a) (m:=m) hd
    intro v hv hg
    rcases (hy v).mp (h ((hx v).mpr (.inl hg))) with hh|hh|hh
    · exact hh
    · omega
    rw [lone_mem _ hv] at hh
    rw [hh] at hg
    exact (lone_fresh hp he _ _ hg).elim
  have hv := value_large (by omega : 1 ≤ p) z.2
  have hh := (hy _).mp (h ((hx _).mpr (.inr (.inr ((lone_mem _ hv).mpr rfl)))))
  rcases hh with hh|hh|hh
  · exact (lone_fresh hp he _ _ hh).elim
  · omega
  exact value_inj ((lone_mem _ hv).mp hh)

theorem oriented_error (hd : 256*k < d) (hp : 256*k < p) (he : p ≠ d)
    {P Q : ℕ} (hL : L=P+22+Q)
    (ha : ∀ z : Label k d, (encCNF (assembly a m z)).length = P)
    (hb : ∀ u : Key p, (encCNF (lone b r u)).length = Q)
    (hu : (∀ i ∈ C.inputSupport, i.val ≠ P+7) ∨
          (∀ i ∈ C.inputSupport, i.val ≠ Q+7))
    (B : Interpretation σ Bool) :
    2^(256*k^2+8*k+d+p) ≤ errorWidth C B := by
  have hh (z : Label k d × Key p) : ∃ x ∈ wrong C B, Together a m b r z x := by
    have hs : Sunny (lone b r z.2) := sunny _ _ _
    rcases hu with hu|hu
    · exact switched_error (sunny a m z.1) hs (by rw [ha,hb];exact hL) (by rw [ha];exact hu) B
    obtain ⟨x,hx,hh⟩ := switched_error (C:=C) hs (sunny a m z.1)
      (by rw [ha,hb];omega) (by rw [hb];exact hu) B
    refine ⟨x,hx,fun v => ?_⟩
    rw [hh]
    tauto
  choose e hw ht using hh
  have hi (z w : Label k d × Key p) (hs : SatRobust.support (e z) ⊆ SatRobust.support (e w)) :
      z=w := together_unique hd hp he (ht z) (ht w) hs
  have hinj : Injective e := fun z w h => hi z w (by rw [h])
  have hc : (univ.image e).card = 2^(256*k^2+8*k+d+p) := by
    rw [card_image_of_injective _ hinj,card_univ,Fintype.card_prod,label_card,
      Fintype.card_fin,← pow_add]
  have he : univ.image e ⊆ wrong C B := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact hw z
  have ht : Independent (univ.image e) := by
    intro x hx y hy hs
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact congrArg e (hi z w hs)
  exact hc.symm.trans_le (le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr he,ht⟩))

end QGCT.Quantum.SatEntropy
