module

public import QGCT.Quantum.IndexSegments

/-!
# Random access to every off-diagonal coordinate of a free submatrix

All arcs internal to X can be arbitrary. A query changes three coordinates
among the fresh route vertices. It accepts exactly the selected matrix
entry, even with arbitrary other entries inside X.
-/

@[expose] public section

noncomputable section

open Finset Equiv Equiv.Perm Cslib QGCT.BooleanSemantics

namespace QGCT.Quantum.Access

variable {m : ℕ} {X : Finset (Fin m)} {L : Finset (Fin (m*m))} {σ : Perm (Fin m)}

abbrev edge (p q : Fin m) := finProdFinEquiv (p,q)

@[simp] lemma edge_eq {i j p q : Fin m} : edge i j = edge p q ↔ i = p ∧ j = q := by
  simp [edge]

namespace Routes

variable (R : Routes X L)

def background (X : Finset (Fin m)) (σ : Perm (Fin m)) (x : BitString (m*m))
    (t : Fin (m*m)) : Bool :=
  let z := finProdFinEquiv.symm t
  if z.1 ∈ X ∧ z.2 ∈ X then x t else decide (σ z.1 = z.2)

def query (σ : Perm (Fin m)) (x : BitString (m*m)) (i j : ↥X) (t : Fin (m*m)) : Bool :=
  if t = edge (R.b j) (R.c j) then false else
    if t = edge (R.b j) (R.s i) ∨ t = edge (R.r j) (R.c j) then true else
      background X σ x t

lemma fixed (x : BitString (m*m)) (i j : ↥X) {p q : Fin m} (hp : p ∈ X) (hq : q ∈ X) :
    R.query σ x i j (edge p q) = x (edge p q) := by
  have h₁ : p ≠ R.b j := fun h => R.freshL _ (show R.b j ∈ X from h ▸ hp)
  have h₂ : p ≠ R.r j := fun h => R.freshL _ (show R.r j ∈ X from h ▸ hp)
  simp only [query,edge_eq,h₁,h₂,false_and,or_self,ite_false,background,edge,
    Equiv.symm_apply_apply,hp,hq,and_self,ite_true]

lemma outside (x : BitString (m*m)) (i j : ↥X) {t : Fin (m*m)} (ht : t ∉ L) :
    R.query σ x i j t = background X σ x t := by
  have h₁ : t ≠ edge (R.b j) (R.c j) := fun h => ht (h.symm ▸ R.arc (true,j) (true,j))
  have h₂ : t ≠ edge (R.b j) (R.s i) := fun h => ht (h.symm ▸ R.arc (true,j) (false,i))
  have h₃ : t ≠ edge (R.r j) (R.c j) := fun h => ht (h.symm ▸ R.arc (false,j) (true,j))
  simp [query,h₁,h₂,h₃]

private lemma row (x : BitString (m*m)) (i j : ↥X) (p q : Fin m)
    (hp : p ≠ R.b j) (hp' : p ≠ R.r j) :
    R.query σ x i j (edge p q) = if p ∈ X ∧ q ∈ X then x (edge p q) else decide (σ p = q) := by
  simp only [query,edge_eq,hp,hp',false_and,or_self,ite_false,background,edge,Equiv.symm_apply_apply]

private lemma forced (h : R.Segments σ) (x : BitString (m*m)) (i j : ↥X)
    {ρ : Perm (Fin m)} (he : ∀ p, R.query σ x i j (edge p (ρ p)) = true) :
    ρ i.val = j.val := by
  have hb : R.b j ∉ X := R.freshL _
  have hb' : ρ (R.b j) = R.s i := by
    have hq := he (R.b j)
    by_contra hn
    simp only [query,edge_eq,hn,R.rb j j |>.symm,false_and,and_false,or_self,ite_false,
      background,edge,Equiv.symm_apply_apply,hb,(h j).2.2.2] at hq
    split at hq
    · contradiction
    · rename_i ha
      exact ha ⟨trivial,(of_decide_eq_true hq).symm⟩
  have hi : ρ i.val ≠ σ i.val := by
    rw [(h i).2.1]
    exact fun he => R.xl i _ (ρ.injective (he.trans hb'.symm))
  have hy : ρ i.val ∈ X := by
    by_contra hn
    have hq := he i.val
    rw [R.row x i j _ _ (R.xl _ _) (R.xl _ _)] at hq
    simp [hn,Ne.symm hi] at hq
  let y : ↥X := ⟨ρ i.val,hy⟩
  by_contra hn
  have hne : R.r y ≠ R.r j := fun h => hn (congrArg Subtype.val (R.r_inj h))
  have hq := he (R.r y)
  rw [R.row x i j _ _ (R.rb _ _) hne,ite_eq_right (fun h => R.freshL _ h.1),
    (h y).1,decide_eq_true_eq] at hq
  exact R.xl i _ (ρ.injective hq)

theorem project (hσ : σ.IsCycleOn Set.univ) (h : R.Segments σ)
    (x : BitString (m*m)) (i j : ↥X) (hij : i.val ≠ j.val) :
    directedHamiltonian m (R.query σ x i j) = x (edge i.val j.val) := by
  apply Bool.eq_iff_iff.mpr
  rw [directedHamiltonian_iff]
  constructor
  · rintro ⟨ρ,_,hρ⟩
    have he := hρ i.val
    rw [R.forced h x i j hρ] at he
    exact (R.fixed x i j i.property j.property).symm.trans he
  · intro hx
    obtain ⟨τ,hτ,hi,hr,hb,hother⟩ := move_segment hσ (h j).1 (h j).2.1 (h j).2.2.1
      (i := i.val) (R.xl _ _) hij (R.xr _ _) (R.xl _ _) (R.xl _ _).symm
      (R.apart _ _) (R.rb _ _) (R.xr _ _) (R.xl _ _) (R.apart _ _).symm
    refine ⟨τ,hτ,fun p => ?_⟩
    by_cases hpi : p = i.val
    · subst p
      rw [hi]
      exact (R.fixed x i j i.property j.property).trans hx
    by_cases hpr : p = R.r j
    · subst p
      rw [hr,(h j).2.2.2]
      change R.query σ x i j (edge _ _) = true
      simp [query,R.rb]
    by_cases hpb : p = R.b j
    · subst p
      rw [hb,(h i).2.1]
      change R.query σ x i j (edge _ _) = true
      simp [query,R.sc]
    change R.query σ x i j (edge _ _) = true
    rw [hother p hpi hpr hpb,R.row x i j _ _ hpb hpr]
    have hn : ¬(p ∈ X ∧ σ p ∈ X) := by
      rintro ⟨hp,hq⟩
      rw [(h ⟨p,hp⟩).2.1] at hq
      exact R.freshR _ hq
    rw [ite_eq_right hn,decide_eq_true_eq]

end Routes
end QGCT.Quantum.Access
