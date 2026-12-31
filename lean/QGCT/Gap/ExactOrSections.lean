module

public import QGCT.Gap.ExactOrInputs

/-!
# Sections of an arbitrary truth table

At each old row the seven-bit section either agrees
everywhere with seven or differs at some point. Every
coordinate forced on all agreeing rows must therefore
be read by the network. No other condition on the
differing sections is used in this count.
-/

@[expose] public section

noncomputable section

namespace QGCT.Gap.PairTests.Isolation.ExactOr

open scoped Classical
open Finset

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Batch

variable {n r m k : ℕ}

open Certificate
open QGCT.Masking (shift)
variable {D : BitString n → Prop} {P : Scheme D} {f x y z u v w : Wire n}
  {A : Book n} {G : Finset (Wire n)} {ρ σ : Slice n r}
  {e : Vertex ⊕ Fin r ≃ Fin n} {g : Wire r} {hg : g (ground r) = false}
  {R : BitString r → Prop} {a b : BitString r} {p q : Row} {i j l : Vertex}

def outside (e : Vertex ⊕ Fin r ≃ Fin n) (f : Wire n) : Wire r :=
  fun s => decide (∃ p, f (install e p s) ≠ seven p)

theorem outside_low : outside e f a = false ↔ ∀ p, f (install e p a) = seven p := by
  simp [outside]

structure Sections (e : Vertex ⊕ Fin r ≃ Fin n) (f : Wire n) (g : Wire r) : Prop where
  visible : Shows e (Negative g) f
  marked : ∀ i, g (point i) = true → ∃ p, f (install e p (point i)) ≠ seven p
  rise : ∀ p, seven p = false → ∃ s, f (install e p s) = true

structure Covers (e : Vertex ⊕ Fin r ≃ Fin n) (f : Wire n) (g : Wire r) (p : Row)
    (u : Wire r) : Prop where
  dark : ∀ s, g s = false → u s = false
  lit : ∀ s, f (install e p s) = true → u s = true

theorem Sections.of_outside (ha : ∀ p, f (install e p (ground r)) = seven p)
    (hr : ∀ p, seven p = false → ∃ s, f (install e p s) = true) :
    Sections e f (outside e f) :=
  ⟨⟨outside_low.mpr ha,fun _ hs => outside_low.mp hs⟩,
    fun _ h => of_decide_eq_true h,hr⟩

theorem Sections.nonbase (h : Sections e f g) : f ∉ base n := by
  intro hb
  obtain ⟨i,hi⟩ := mem_base.mp hb
  have hu (j : Vertex) : i = e (.inl j) := by
    obtain ⟨a,b,ha,hb⟩ := h.visible.witness j
    rw [← hi] at hb
    exact ha i hb
  exact (by decide : (0 : Vertex) ≠ 1) (Sum.inl.inj (e.injective ((hu 0).symm.trans (hu 1))))

theorem Sections.nonstatic (h : Sections e f g) : ¬ Static f := by
  obtain ⟨a,b,_,ha⟩ := h.visible.witness 0
  rintro ⟨c,rfl⟩
  exact ha rfl

theorem Sections.hidden (h : Sections e f g) (ht : P.Trimmed f)
    (hx : x ∈ hiddenInputs e (cofactor e g hg p)) : (P.users x).Nonempty := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have hh := (mem_filter.mp hi).2
  have hu : g (point i) = true := Bool.eq_true_of_not_eq_false (fun he => by
    have h := hh _ he
    simp [point] at h)
  obtain ⟨q,hq⟩ := h.marked i hu
  have hs : Along (e (.inr i)) (install e q (point i)) (install e q (ground r)) := by
    intro j
    obtain ⟨v,rfl⟩ := e.surjective j
    cases v <;> simp [point,ground]
  have he : f (install e q (point i)) ≠ f (install e q (ground r)) := by
    rwa [h.visible.eq _ hg]
  have hg' := (P.mem_all.mp ht.output).resolve_left h.nonbase
  let a := install e q (point i)
  let b := install e q (ground r)
  let T := P.gates.filter (fun w => w a ≠ w b)
  obtain ⟨w,hw,hm⟩ := T.exists_min_image P.rank ⟨_,mem_filter.mpr ⟨hg',he⟩⟩
  obtain ⟨hw,hh⟩ := mem_filter.mp hw
  obtain ⟨v,hv,hd⟩ := (changes (P:=P) hs).gate _ hw hh
  have hp := (P.mem_all.mp (P.source hw hv)).resolve_right
    (fun hg => (P.lower hw hv).not_ge (hm _ (mem_filter.mpr ⟨hg,hd⟩)))
  exact ⟨w,Net.mem_users.mpr ⟨hw,(changes (P:=P) hs).input _ hp hd ▸ hv⟩⟩
end QGCT.Gap.PairTests.Isolation.ExactOr
