module

public import QGCT.Gap.ExactOrOrientation

/-!
# Propagating suppression to high primary settings

At a high coordinate, an OR is controlled by the path.
An AND would have been controlled before the coordinate
was raised. A tight pinning there forces its other parent
to be suppressed, and the unique path transports this fact.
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

variable {B : First P f e} {F : Bool → Bool → Bool}

def StopsAt (F : Bool → Bool → Bool) (c : Bool) := ∀ s t, F c s = F c t

theorem control (hu : A.tag u = x) (hw : A.tag (entry F u v) = z)
    (h : StopsAt F (u (ref ρ))) : Controls ρ x z := by
  subst x z
  intro s hs
  have he : u s = u (ref ρ) := by simpa [Book.tag] using hs
  exact congrArg (fun d => d ^^ A.twist (entry F u v)) (by
    change F (u s) (v s) = F (u (ref ρ)) (v (ref ρ))
    rw [he]
    exact h _ _)

theorem neutral (hF : F = Bool.and ∨ F = Bool.or)
    (hu : A.tag u = x) (hw : A.tag (entry F u v) = z)
    (h : ¬Controls ρ x z) : ∀ c, F (u (ref ρ)) c = c := by
  have hn : ¬StopsAt F (u (ref ρ)) := fun hh => h (control hu hw hh)
  rcases hF with rfl|rfl <;> cases h : u (ref ρ) <;> simp [h,StopsAt] at hn ⊢

theorem high_path (h : UsesBlock P A e) (hs : SingleSign P A (cofactor e g hg q))
    (hx : Trail P (e (.inl i)) x) (hq : Responsive e (Negative g) q i x)
    (hp : Responsive e (Negative g) p i x)
    (ho : Responsive e (Negative g) (clearAt p i) i x) (hi : p i = true)
    (hc : noWaste P A (cofactor e g hg (clearAt p i))) :
    Good P A (cofactor e g hg p) x := by
  induction hx with
  | start => exact .flat (by intro s; simp [source,cofactor])
  | @next x z hx hu ih =>
    obtain ⟨y,hn,he,F,hF,u,hu',v,hv,hx',hy',hw,hz⟩ := h.actual.parent hu.gate hu.edge
    have hq' := hq.before hx hu
    have hp' := hp.before hx hu
    have ho' := ho.before hx hu
    have hh := ih hq' hp' ho'
    rcases hF with rfl|rfl
    · have he' : clearAt p i i = false := by simp [clearAt]
      have hc' := low_path h hs hx hq' ho' he'
      have hj : Controls (cofactor e g hg (clearAt p i)) x z := by
        apply control hx' hz
        rw [show u (ref (cofactor e g hg (clearAt p i))) = false from
          (tracks_primary h hs hx hq' ho' hu' hx' hg).trans he']
        simp [StopsAt]
      have hy : y ∈ P.args z := by simp [he]
      have hr := hc _ hu.gate (Or.inr ⟨_,hu.edge,hc',hj⟩) _ hy
      have hh' : Good P A (cofactor e g hg p) y :=
        sibling_good (ρ:=cofactor e g hg (clearAt p i)) (σ:=cofactor e g hg p)
          hx hu hy hn.symm (fun _ => Iff.rfl)
          (fun s => install_along e s (clear_only p i).symm) hr
      exact .both hu.gate (by simp [he,hh,hh'])
    apply Good.fixed hu.gate hu.edge hh
    apply control hx' hz
    rw [show u (ref (cofactor e g hg p)) = true from
      (tracks_primary h hs hx hq' hp' hu' hx' hg).trans hi]
    simp [StopsAt]

theorem fork_credit (B : First P f e) (ht : P.Trimmed f) (hf : Shows e R f)
    {S : Wire n → Prop} [DecidablePred S] (h : ∀ i ∈ B.early, S (B.node i)) :
    B.early.card ≤ ∑ x ∈ P.all.filter S, P.excess x := by
  have hs : B.fixed ⊆ P.all.filter S := by
    intro x hx
    refine mem_filter.mpr ⟨(Net.mem_forks.mp (B.forks ht hx)).1,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact h _ hi
  rw [← B.size ht hf]
  apply le_trans _ (sum_le_sum_of_subset (f:=P.excess) hs)
  simpa using sum_le_sum (s:=B.fixed) (fun _ hx => Net.fork_excess (B.forks ht hx))

theorem favored_clear (hp : Favored l p) (i : Vertex) : Favored l (clearAt p i) := by
  obtain ⟨hp,t,ht,ht',h⟩ := hp
  exact ⟨clear_rejected hp i,t,ht,ht',by simp [clearAt,h]⟩

def onBits (p : Row) := univ.filter (fun i => p i = true)

theorem clear_decreases (h : p i = true) : (onBits (clearAt p i)).card < (onBits p).card := by
  apply card_lt_card
  refine ⟨?_,fun hs => ?_⟩
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(Bool.and_eq_true _ _ |>.mp (mem_filter.mp hj).2).1⟩
  have hh := hs (mem_filter.mpr ⟨mem_univ i,h⟩)
  simp [onBits,clearAt] at hh

end QGCT.Gap.PairTests.Isolation.ExactOr
