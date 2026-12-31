module

public import QGCT.Quantum.SwitchPin
public import QGCT.Quantum.SwitchParity

/-!
# A three-coordinate restriction with three different rows

For any two distinct nondiagonal arcs and a third arc on fresh
vertices, the graph can realize (x AND y) OR z on those three bits.
This remains true with a bounded number of arbitrary extra settings,
even if some of them connect endpoints of the first two arcs.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm Cslib
open QGCT.BooleanSemantics

namespace QGCT.Quantum.Switch

variable {m n : ℕ}

def table (i j l : Fin n) (w : BitString n) (a b c : Bool) : BitString n :=
  fun p => if p = i then a else if p = j then b else if p = l then c else w p

def ThreeRows (f : BooleanFunction n) (i j l : Fin n) (R : Finset (Fin n))
    (z : BitString n) : Prop :=
  ∃ w : BitString n, (∀ p ∈ R, w p = z p) ∧
    ∀ a b c, f (table i j l w a b c) = ((a && c) || b)

variable {X : Finset (Fin m)} {u v g d b e : Fin m} {F : Frame m}
  {Q ρ : Perm (Fin m)} {R : Finset (Fin (m*m))}

namespace Placed

theorem allowed (h : Placed F X u v g d b e) (he : e ∉ X)
    (hQ : ∀ p ∈ X ∪ F.cuts, p ∉ ({u,F.r,F.b} : Finset (Fin m)) → Q p ∉ X)
    (hv : Q u = v) (hd : Q F.r = d) (hy : Q F.b = e)
    (hs : ∀ p, ρ p = Q p ∨ ρ p = Q (F.turn p) ∨
      (p ∈ X ∧ ρ p ∈ X ∧ (p,ρ p) ≠ (u,v) ∧ (p,ρ p) ≠ (F.g,d))) :
    ∀ p, F.Allowed p (Q.symm (ρ p)) := by
  have fixed (t : Fin m) (ht : t ∉ F.cuts) : ρ t = Q t := by
    rcases hs t with h | h | ⟨htx, _⟩
    · exact h
    · exact h.trans (congrArg Q (F.turn_fixed ht))
    have ht' : t ∉ ({u,F.r,F.b} : Finset (Fin m)) := by
      intro hm
      rcases h.location with h' | h' | h' <;> simp [h'] at hm <;> apply ht <;> simp <;> tauto
    have ho := hQ t (mem_union_left _ htx) ht'
    obtain ⟨p,hp⟩ := ρ.surjective (Q t)
    rcases hs p with h | h | h
    · exact (show p = t from Q.injective (h.symm.trans hp)) ▸ hp
    · have hpt := F.turn.injective ((Q.injective (h.symm.trans hp)).trans (F.turn_fixed ht).symm)
      exact hpt ▸ hp
    · exact (ho (hp ▸ h.2.1)).elim
  intro p
  by_cases hp : p ∈ F.cuts
  swap
  · exact Or.inl (Q.symm_apply_eq.mpr (fixed p hp))
  rcases hs p with h' | h' | ⟨hpx, hq, hx, hz⟩
  · exact Or.inl (Q.symm_apply_eq.mpr h')
  · exact Or.inr (Or.inl (Q.symm_apply_eq.mpr h'))
  let q := Q.symm (ρ p)
  have hqp : Q q = ρ p := Q.apply_symm_apply _
  have hqc : q ∈ F.cuts := by
    by_contra h'
    have h'' := ρ.injective ((fixed q h').trans hqp)
    exact h' (h''.symm ▸ hp)
  have hqs : q ∈ ({u,F.r,F.b} : Finset (Fin m)) := by
    by_contra hn
    exact hQ q (mem_union_right _ hqc) hn (hqp.symm ▸ hq)
  simp only [mem_insert, mem_singleton] at hqs
  have hq' : q = u ∨ q = F.r := by
    rcases hqs with h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact (he ((hqp.symm.trans ((congrArg Q h').trans hy)) ▸ hq)).elim
  have hxu : p = u → q ≠ u := by
    intro hpu hqu
    exact hx (Prod.ext hpu (hqp.symm.trans ((congrArg Q hqu).trans hv)))
  have hzg : p = F.g → q ≠ F.r := by
    intro hpg hqr
    exact hz (Prod.ext hpg (hqp.symm.trans ((congrArg Q hqr).trans hd)))
  rcases h.clean _ hp hpx with hpu | hpg
  · have hqr := hq'.resolve_left (hxu hpu)
    rcases h.location with h' | h' | h'
    · exact (hzg (hpu.trans h') hqr).elim
    · exact (hxu hpu (hqr.trans h'.symm)).elim
    · exact Or.inr (Or.inr (Or.inr ⟨hpu.trans h', hqr⟩))
  · have hqu := hq'.resolve_right (hzg hpg)
    rcases h.location with h' | h' | h'
    · exact (hxu (hpg.trans h'.symm) hqu).elim
    · exact (hzg hpg (hqu.trans h')).elim
    · exact Or.inr (Or.inr (Or.inl ⟨hpg, hqu.trans h'⟩))

end Placed

theorem safe_graph (hu : u ∈ X) (hv : v ∈ X) (hg : g ∈ X) (hd : d ∈ X)
    (huv : u ≠ v) (hgd : g ≠ d) (hxz : (u,v) ≠ (g,d))
    (hb : b ∉ X) (he : e ∉ X) (hbe : b ≠ e) (hm : 2 * (X.card + 6) ≤ m)
    (hr : ∀ p q, edge p q ∈ R → p ∈ insert e (insert b X) ∧ q ∈ insert e (insert b X))
    (hsafe : Safe R u v g d b e) (z : BitString (m*m)) :
    ThreeRows (directedHamiltonian m) (edge u v) (edge g d) (edge b e) R z := by
  obtain ⟨F,h⟩ := place hu hv hg hd huv hgd hxz hb he hbe (by omega)
  obtain ⟨Q,hQ,hP,hx,hz,hy,hout⟩ := h.realize_full hv hd he hm
  have hfg := h.first
  have hfb := h.test
  subst g b
  let P := Q * F.turn
  let w : BitString (m*m) := fun t =>
    if t ∈ R then z t else
      let a := (finProdFinEquiv.symm t : Arc m)
      decide (a.2 = Q a.1 ∨ a.2 = P a.1)
  have hQclean (p : Fin m) : edge p (Q p) ∉ R := fun hp =>
    (h.pinned (ρ := Q) hout hx hz hy hsafe hr (fun _ => Or.inl rfl) p hp).2.1 rfl
  have hPclean (p : Fin m) : edge p (P p) ∉ R := fun hp =>
    (h.pinned (ρ := P) hout hx hz hy hsafe hr (fun _ => Or.inr (Or.inl rfl)) p hp).2.2 rfl
  have hout' (p) (hp : p ∈ X ∪ F.cuts) (hn : p ∉ ({u,F.r,F.b} : Finset (Fin m))) :
      Q p ∉ X := fun hpx => hout _ (mem_insert_of_mem hp) hn (mem_insert_of_mem (mem_union_left _ hpx))
  have hzx : edge F.g d ≠ edge u v := fun heq => hxz (finProdFinEquiv.injective heq.symm)
  have hyx : edge F.b e ≠ edge u v := fun heq =>
    hb ((Prod.mk.inj (finProdFinEquiv.injective heq)).1.symm ▸ hu)
  have hyz : edge F.b e ≠ edge F.g d := fun heq =>
    F.gb (Prod.mk.inj (finProdFinEquiv.injective heq)).1.symm
  refine ⟨w, fun p hp => by simp [w,hp], ?_⟩
  intro a c t
  let x := table (edge u v) (edge F.g d) (edge F.b e) w a c t
  have h₁ : x (edge u v) = a := by simp [x,table]
  have h₂ : x (edge F.g d) = c := by simp [x,table,hzx]
  have h₃ : x (edge F.b e) = t := by simp [x,table,hyx,hyz]
  have hturn : F.turn u ≠ u := by
    rcases h.location with h' | h' | h'
    · rw [h', F.turn_g]; exact F.gr.symm
    · rw [h', F.turn_r]; exact F.ra.symm
    · rw [h', F.turn_a]; exact F.ab.symm
  have hvalue : directedHamiltonian m x = true ↔ (a = true ∧ t = true) ∨ c = true := by
    constructor
    · intro ha
      obtain ⟨ρ,hρ,hrho⟩ := directedHamiltonian_iff.mp ha
      by_cases hcase : ρ F.g = Q F.r
      · right
        have h0 := hrho F.g
        rw [hcase, hz] at h0
        exact h₂.symm.trans h0
      left
      have hbase : ∀ p, ρ p = Q p ∨ ρ p = Q (F.turn p) ∨ edge p (ρ p) ∈ R := by
        intro p
        by_cases hm' : edge p (ρ p) ∈ R
        · exact Or.inr (Or.inr hm')
        by_cases h1 : (p,ρ p) = (u,v)
        · obtain ⟨hp,hq⟩ := Prod.mk.inj h1
          exact Or.inl (hq.trans (hx.symm.trans (congrArg Q hp.symm)))
        by_cases h2 : (p,ρ p) = (F.g,d)
        · obtain ⟨hp,hq⟩ := Prod.mk.inj h2
          exact (hcase (hp ▸ hq.trans hz.symm)).elim
        by_cases h3 : (p,ρ p) = (F.b,e)
        · obtain ⟨hp,hq⟩ := Prod.mk.inj h3
          exact Or.inl (hq.trans (hy.symm.trans (congrArg Q hp.symm)))
        have hh := hrho p
        change x (edge p (ρ p)) = true at hh
        have h4 : ρ p = Q p ∨ ρ p = P p := by
          simp only [x,table,w,ite_eq_right hm',edge,EmbeddingLike.apply_eq_iff_eq,
            ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,Equiv.symm_apply_apply,
            decide_eq_true_eq] at hh
          exact hh
        exact h4.imp id Or.inl
      have hchange : ∀ p, ρ p = Q p ∨ ρ p = Q (F.turn p) ∨
          (p ∈ X ∧ ρ p ∈ X ∧ (p,ρ p) ≠ (u,v) ∧ (p,ρ p) ≠ (F.g,d)) := by
        intro p
        refine (hbase p).imp id (Or.imp id ?_)
        intro hp
        have ht := (h.pinned hout hx hz hy hsafe hr hbase p hp).1
        have hm' : p ∈ X ∧ ρ p ∈ X := by
          rcases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
          · exact ⟨h₁.symm ▸ hu,h₂.symm ▸ hd⟩
          exact ⟨h₁.symm ▸ hg,h₂.symm ▸ hv⟩
        exact ⟨hm'.1,hm'.2,fun heq => hsafe.first (by simpa only [edge,heq] using hp),
          fun heq => hsafe.second (by simpa only [edge,heq] using hp)⟩
      have hident := F.unique_cycle hQ hρ (h.allowed he hout' hx hz hy hchange) hcase
      subst ρ
      exact ⟨h₁.symm.trans (by rw [← hx]; exact hrho u),
        h₃.symm.trans (by rw [← hy]; exact hrho F.b)⟩
    · rintro (⟨ha,ht⟩ | hc)
      · apply directedHamiltonian_iff.mpr
        refine ⟨Q,hQ,fun p => ?_⟩
        have hne : edge p (Q p) ≠ edge F.g d := by
          intro heq
          obtain ⟨hpg,hqd⟩ := Prod.mk.inj (finProdFinEquiv.injective heq)
          exact F.gr (Q.injective ((hpg ▸ hqd).trans hz.symm))
        change x (edge p (Q p)) = true
        simp only [x,table,ha,ht,ite_eq_right hne,w,ite_eq_right (hQclean p),
          edge,Equiv.symm_apply_apply]
        simp
      · apply directedHamiltonian_iff.mpr
        refine ⟨P,hP,fun p => ?_⟩
        have hne : edge p (P p) ≠ edge u v := by
          intro heq
          obtain ⟨hpu,hpv⟩ := Prod.mk.inj (finProdFinEquiv.injective heq)
          exact hturn (Q.injective ((hpu ▸ hpv).trans hx.symm))
        have hne' : edge p (P p) ≠ edge F.b e := by
          intro heq
          obtain ⟨hpb,hpe⟩ := Prod.mk.inj (finProdFinEquiv.injective heq)
          have hh : P F.b = e := hpb ▸ hpe
          have heq' : Q F.c = e := by simpa [P] using hh
          exact F.bc (Q.injective (hy.trans heq'.symm))
        change x (edge p (P p)) = true
        simp only [x,table,hc,ite_eq_right hne,ite_eq_right hne',w,ite_eq_right (hPclean p),
          edge,Equiv.symm_apply_apply]
        simp
  change directedHamiltonian m x = _
  exact Bool.eq_iff_iff.mpr (by simpa using hvalue)

theorem graph (hu : u ∈ X) (hv : v ∈ X) (hg : g ∈ X) (hd : d ∈ X)
    (huv : u ≠ v) (hgd : g ≠ d) (hxz : (u,v) ≠ (g,d))
    (hb : b ∉ X) (he : e ∉ X) (hbe : b ≠ e) (hm : 2 * (X.card + 6) ≤ m)
    (hr : ∀ p q, edge p q ∈ R → p ∈ X ∧ q ∈ X)
    (hxr : edge u v ∉ R) (hzr : edge g d ∉ R) (z : BitString (m*m)) :
    ThreeRows (directedHamiltonian m) (edge u v) (edge g d) (edge b e) R z := by
  refine safe_graph hu hv hg hd huv hgd hxz hb he hbe hm (R := R)
    (fun p q h => ⟨mem_insert_of_mem (mem_insert_of_mem (hr p q h).1),
      mem_insert_of_mem (mem_insert_of_mem (hr p q h).2)⟩)
    ⟨hxr,hzr,fun h => hb (hr b e h).1,?_,?_⟩ z
  · intro p q h _ hq
    exact he (hq ▸ (hr p q h).2)
  intro p q h hp
  exact (hb (hp ▸ (hr p q h).1)).elim

end QGCT.Quantum.Switch
