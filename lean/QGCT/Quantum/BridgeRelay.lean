module

public import QGCT.Quantum.BridgeInsert

/-!
# An optional directed edge carried by one fresh coordinate

Add the three vertices u,w,v in a segment. If a tour uses the
designated edge a→b, replace it by a→u→w→v→b. Otherwise put the
segment in reverse order after the backup vertex p. Its middle
vertex forces one of these two traversals. The only new coordinate
depending on the old a→b bit is u→w.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm QGCT.BooleanSemantics

namespace QGCT.Quantum.Bridge

variable {m : ℕ} {D : Finset (Fin m)} {a b p u v w : Fin m} {G : Graph m}

def relay (D : Finset (Fin m)) (G : Graph m) (p a b u w v : Fin m) : Graph m :=
  fun i j =>
    if i = a then j = u ∨ (j ∈ D ∧ j ≠ b ∧ G a j)
    else if i = p then j = v ∨ (j ∈ D ∧ G p j)
    else if i = u then (j = w ∧ G a b) ∨ (j ∈ D ∧ G p j)
    else if i = w then j = u ∨ j = v
    else if i = v then j = w ∨ j = b
    else j ∈ D ∧ G i j

structure Ports (D : Finset (Fin m)) (p a b u w v : Fin m) : Prop extends Triple D u w v where
  backup : p ∈ D
  source : a ∈ D
  target : b ∈ D
  separate : a ≠ p

def zone (D : Finset (Fin m)) (u w v : Fin m) := insert v (insert w (insert u D))

def off (G : Graph m) (a b : Fin m) : Graph m :=
  fun i j => G i j ∧ (i = a → j ≠ b)

def on (G : Graph m) (a b : Fin m) : Graph m :=
  fun i j => G i j ∧ (i = a → j = b)

private theorem anti_pair {ρ : Perm (Fin m)} (hc : ρ ∈ cyclesOn (zone D u w v))
    (hp : p ∈ D) (hw : w ∉ D) {x : Fin m} (hx : x ∉ D) (he : ρ w = x) : ρ x ≠ w := by
  intro h
  have hi : w ∈ zone D u w v := by simp [zone]
  have hj : p ∈ zone D u w v := by simp [zone,hp]
  have hpow (n : ℕ) : (ρ^n) w = w ∨ (ρ^n) w = x := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ',Perm.mul_apply]
      rcases ih with h' | h'
      · exact Or.inr (by rw [h',he])
      exact Or.inl (by rw [h',h])
  obtain ⟨n,hn⟩ := ((mem_cyclesOn.mp hc).1.2 hi hj).exists_nat_pow_eq
  have h' := hpow n
  rw [hn] at h'
  exact h'.elim (ne_of_mem_of_not_mem hp hw) (ne_of_mem_of_not_mem hp hx)

namespace Ports

variable (h : Ports D p a b u w v)
include h

private lemma to_relay {i j : Fin m}
    (he : strand D (off G a b) p v w u i j ∨ G a b ∧ strand D (on G a b) a u w v i j) :
    relay D G p a b u w v i j := by
  obtain ⟨⟨hu,hw,hv,huw,huv,hwv⟩,hp,ha,hb,hap⟩ := h
  unfold strand off on at he
  unfold relay
  grind

private lemma from_off {ρ : Perm (Fin m)}
    (hc : ρ ∈ cyclesOn (zone D u w v))
    (ht : ∀ i ∈ zone D u w v, relay D G p a b u w v i (ρ i)) (he : ρ w = u) :
    ∀ i ∈ zone D u w v, strand D (off G a b) p v w u i (ρ i) := by
  have hne := anti_pair hc h.backup h.middle h.first he
  obtain ⟨⟨hu,hw,hv,huw,huv,hwv⟩,hp,ha,hb,hap⟩ := h
  have pred (x : Fin m) (hx : x ∈ zone D u w v) : relay D G p a b u w v (ρ.symm x) x := by
    simpa only [Equiv.apply_symm_apply] using ht (ρ.symm x) ((mem_cyclesOn.mp hc).1.inv.1.mapsTo hx)
  have hw' := pred w (by simp [zone])
  have hv' := pred v (by simp [zone])
  have hw₁ : ρ.symm w ≠ u := fun e => hne (ρ.symm_apply_eq.mp e |>.symm)
  have hv₁ : ρ.symm v ≠ w := fun e => huv (he.symm.trans (ρ.symm_apply_eq.mp e).symm)
  have hw₂ : ρ v = w := by
    apply (ρ.symm_apply_eq.mp _).symm
    unfold relay at hw'
    grind
  have hv₂ : ρ p = v := by
    apply (ρ.symm_apply_eq.mp _).symm
    unfold relay at hv'
    grind
  have ha₁ : ρ a ≠ u := fun h => (ne_of_mem_of_not_mem ha hw) (ρ.injective (h.trans he.symm))
  intro i hi
  have hr := ht i hi
  unfold relay at hr
  unfold strand off
  grind

private lemma from_on {ρ : Perm (Fin m)}
    (hc : ρ ∈ cyclesOn (zone D u w v))
    (ht : ∀ i ∈ zone D u w v, relay D G p a b u w v i (ρ i)) (he : ρ w = v) :
    ∀ i ∈ zone D u w v, strand D (on G a b) a u w v i (ρ i) := by
  have hne := anti_pair hc h.backup h.middle h.last he
  obtain ⟨⟨hu,hw,hv,huw,huv,hwv⟩,hp,ha,hb,hap⟩ := h
  have pred (x : Fin m) (hx : x ∈ zone D u w v) : relay D G p a b u w v (ρ.symm x) x := by
    simpa only [Equiv.apply_symm_apply] using ht (ρ.symm x) ((mem_cyclesOn.mp hc).1.inv.1.mapsTo hx)
  have hw' := pred w (by simp [zone])
  have hu' := pred u (by simp [zone])
  have hw₁ : ρ.symm w ≠ v := fun e => hne (ρ.symm_apply_eq.mp e |>.symm)
  have hu₁ : ρ.symm u ≠ w := fun e => huv ((ρ.symm_apply_eq.mp e).trans he)
  have hw₂ : ρ u = w := by
    apply (ρ.symm_apply_eq.mp _).symm
    unfold relay at hw'
    grind
  have hu₂ : ρ a = u := by
    apply (ρ.symm_apply_eq.mp _).symm
    unfold relay at hu'
    grind
  have hp₁ : ρ p ≠ v := fun h => (ne_of_mem_of_not_mem hp hw) (ρ.injective (h.trans he.symm))
  have hab : G a b := by
    have hr := ht u (by simp [zone])
    unfold relay at hr
    grind
  intro i hi
  have hr := ht i hi
  unfold relay at hr
  unfold strand on
  grind

theorem spans : Spans (zone D u w v) (relay D G p a b u w v) ↔ Spans D G := by
  have off' : Spans (zone D u w v) (strand D (off G a b) p v w u) ↔ Spans D (off G a b) := by
    rw [zone,show insert v (insert w (insert u D)) = insert u (insert w (insert v D)) by
      ext; simp; tauto]
    exact h.toTriple.reverse.path h.backup
  have on' : Spans (zone D u w v) (strand D (on G a b) a u w v) ↔ Spans D (on G a b) :=
    h.toTriple.path h.source
  constructor
  · rintro ⟨ρ,hρ,ht⟩
    have he : ρ w = u ∨ ρ w = v := by
      have hx := ht w (by simp [zone])
      have hw := h.middle
      have ha := h.source
      have hp := h.backup
      have hu := h.fstMid
      unfold relay at hx
      grind
    rcases he with he | he
    · exact (off'.mp ⟨ρ,hρ,h.from_off hρ ht he⟩).mono fun _ _ _ _ h' => h'.1
    exact (on'.mp ⟨ρ,hρ,h.from_on hρ ht he⟩).mono fun _ _ _ _ h' => h'.1
  rintro ⟨ρ,hρ,ht⟩
  by_cases he : ρ a = b
  · have hh : Spans D (on G a b) := ⟨ρ,hρ,fun i hi => ⟨ht i hi,fun e => e.symm ▸ he⟩⟩
    exact (on'.mpr hh).mono fun _ _ _ _ h' => h.to_relay (Or.inr ⟨he ▸ ht _ h.source,h'⟩)
  have hh : Spans D (off G a b) := ⟨ρ,hρ,fun i hi => ⟨ht i hi,fun e => e.symm ▸ he⟩⟩
  exact (off'.mpr hh).mono fun _ _ _ _ h' => h.to_relay (Or.inl h')

end Ports

end QGCT.Quantum.Bridge
