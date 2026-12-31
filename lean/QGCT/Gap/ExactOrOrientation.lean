module

public import QGCT.Gap.ExactOrResponse

/-!
# Orienting a path without a duplicated polarity

Fix one favored pinning at which every cold vertex has
just one orientation. Every carrier path responsive there
then has its physical sign fixed at every other responsive
pinning. The path follows the positive primary.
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

def Actual (P : Scheme D) (A : Book n) :=
  ∀ z ∈ P.gates, ∃ x y, x ≠ y ∧ P.args z = {x,y} ∧ Physical A z x y

structure UsesBlock (P : Scheme D) (A : Book n)
    (e : Vertex ⊕ Fin r ≃ Fin n) : Prop where
  actual : Actual P A
  primary : ∀ i : Vertex, source (e (.inl i)) ∈ A
  tagged : ∀ i : Vertex, A.tag (source (e (.inl i))) = source (e (.inl i))

def SingleSign (P : Scheme D) (A : Book n) (ρ : Slice n r) :=
  ∀ x ∈ P.all, ρ.Cold x → ∀ u ∈ A, ∀ v ∈ A, A.tag u = x → A.tag v = x → u = v

theorem reverse_physical (h : Physical A z x y) : Physical A z y x := by
  obtain ⟨F,hF,u,hu,v,hv,hx,hy,hw,he⟩ := h
  have hh : entry F u v = entry F v u := by
    funext s
    rcases hF with rfl|rfl
    · exact Bool.and_comm _ _
    exact Bool.or_comm _ _
  rw [hh] at hw he
  exact ⟨F,hF,v,hv,u,hu,hy,hx,hw,he⟩

theorem Actual.parent (h : Actual P A) (hz : z ∈ P.gates) (hx : x ∈ P.args z) :
    ∃ y, x ≠ y ∧ P.args z = {x,y} ∧ Physical A z x y := by
  obtain ⟨u,v,hn,he,hg⟩ := h z hz
  rw [he,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact ⟨_,hn,he,hg⟩
  exact ⟨_,hn.symm,he.trans (pair_comm _ _),reverse_physical hg⟩

theorem has_color (h : UsesBlock P A e) (hx : Trail P (e (.inl i)) x) :
    ∃ u ∈ A, A.tag u = x := by
  cases hx with
  | start => exact ⟨_,h.primary _,h.tagged _⟩
  | next _ hu =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hw,he⟩ := h.actual _ hu.gate
    exact ⟨_,hw,he⟩

theorem oriented (h : UsesBlock P A e) (hs : SingleSign P A (cofactor e g hg q))
    (hx : Trail P (e (.inl i)) x) (hq : Responsive e (Negative g) q i x)
    (hp : Responsive e (Negative g) p i x) (hu : u ∈ A) (he : A.tag u = x)
    (ha : Negative g a) :
    u (install e (clearAt p i) a) = false ∧ u (install e (raise p i) a) = true := by
  induction hx generalizing u with
  | start =>
    have hc : (cofactor e g hg q).Cold (source (e (.inl i))) := by
      intro s _
      simp [cofactor,source]
    rw [hs _ (P.inp (mem_base.mpr ⟨_,rfl⟩)) hc _ hu _ (h.primary i) he (h.tagged i)]
    simp [source,clearAt,raise]
  | @next x z hx hu' ih =>
    obtain ⟨y,hn,hargs,F,hF,v,hv,w,hw,hv',hw',hr,hr'⟩ := h.actual.parent hu'.gate hu'.edge
    have hc : (cofactor e g hg q).Cold z := hq.frozen (hx.next hu') hg
    have hy : y ∈ P.args z := by simp [hargs]
    have hh := hx.sibling hu' hy hn.symm (install_along e a (toggle p i))
    have hvv := ih (hq.before hx hu') (hp.before hx hu') hv hv'
    have hww : w (install e (clearAt p i) a) = w (install e (raise p i) a) := by
      rw [← hw'] at hh
      simpa [Book.tag] using hh
    rw [hs _ (P.node hu'.gate) hc _ hu _ hr he hr']
    have ht := hp _ ha
    rw [← hr'] at ht
    simp only [Book.tag,entry,hvv.1,hvv.2,hww] at ht ⊢
    rcases hF with rfl|rfl <;> simp_all only [Bool.false_and,Bool.true_and,
      Bool.false_or,Bool.true_or,Bool.xor_left_inj,ne_eq] <;>
      revert ht <;> cases w (install e (raise p i) a) <;> simp

theorem tracks_primary (h : UsesBlock P A e) (hs : SingleSign P A (cofactor e g hg q))
    (hx : Trail P (e (.inl i)) x) (hq : Responsive e (Negative g) q i x)
    (hp : Responsive e (Negative g) p i x) (hu : u ∈ A) (he : A.tag u = x)
    (ha : Negative g a) : u (install e p a) = p i := by
  obtain ⟨h₀,h₁⟩ := oriented h hs hx hq hp hu he ha
  cases ht : p i with
  | false => rwa [clear_eq ht] at h₀
  | true => rwa [raise_eq ht] at h₁

theorem low_path (h : UsesBlock P A e) (hs : SingleSign P A (cofactor e g hg q))
    (hx : Trail P (e (.inl i)) x) (hq : Responsive e (Negative g) q i x)
    (hp : Responsive e (Negative g) p i x) (hi : p i = false) :
    Good P A (cofactor e g hg p) x := by
  obtain ⟨u,hu,he⟩ := has_color h hx
  exact .low (hp.frozen hx hg) ⟨u,hu,he,Or.inl ((tracks_primary h hs hx hq hp hu he hg).trans hi)⟩

end QGCT.Gap.PairTests.Isolation.ExactOr
