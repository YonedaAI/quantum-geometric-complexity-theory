module

public import QGCT.Quantum.CrossingTable
public import QGCT.Quantum.DAGCut
public import QGCT.Quantum.Communication

/-!
# Exact communication for an arbitrary fixed crossing table

The possible unions of row neighborhoods distinguish all possible
responses to endpoint queries. Each such union and its complement
form a rejecting input. Different unions disagree on one crossed
query. This gives a communication lower bound using just the two
families of external variables while the crossing block stays fixed.
-/

@[expose] public section

noncomputable section

open Finset Equiv Cslib Cslib.Circuits QGCT.BooleanSemantics

namespace QGCT.Quantum.Pivot.Layout

variable {m : ℕ} {A B D : Finset (Fin m)}
    (L : Layout A B D) (p : ↥D) (W : BitString (m*m))

def reach (X : Finset (Fin m)) : Finset (Fin m) :=
  B.filter fun j => ∃ i ∈ A, i ∈ X ∧ W (finProdFinEquiv (i,L.perm j)) = true

def patterns := A.powerset.image (L.reach W)

def response (X Y : Finset (Fin m)) := directedHamiltonian m (L.endpoints p W X Y)

theorem rejects (ha : A.Nonempty) (hb : B.Nonempty) (X Y : Finset (Fin m)) :
    L.response p W X Y = false ↔ Disjoint (L.reach W X) Y := by
  rw [response,← Bool.not_eq_true,L.endpoint_table p W _ _ ha hb,disjoint_left]
  constructor
  · intro h j hj hy
    obtain ⟨hb,i,hi,hx,hw⟩ := mem_filter.mp hj
    exact h ⟨i,hi,j,hb,hx,hy,hw⟩
  · rintro h ⟨i,hi,j,hj,hx,hy,hw⟩
    exact h (mem_filter.mpr ⟨hj,i,hi,hx,hw⟩) hy

theorem row_equiv (ha : A.Nonempty) (hb : B.Nonempty) (X X' : Finset (Fin m)) :
    L.response p W X = L.response p W X' ↔ L.reach W X = L.reach W X' := by
  constructor
  · intro h
    ext j
    have he := L.rejects p W ha hb X {j}
    rw [h,L.rejects p W ha hb] at he
    simpa [disjoint_singleton_right] using not_congr he.symm
  intro h
  funext Y
  have he := L.rejects p W ha hb X Y
  rw [h,← L.rejects p W ha hb] at he
  exact Bool.eq_iff_iff.mpr (by simpa using not_congr he)

lemma representative (u : ↥(L.patterns W)) : ∃ X, L.reach W X = u.val := by
  obtain ⟨X,_,h⟩ := mem_image.mp u.property
  exact ⟨X,h⟩

theorem message_bound (ha : A.Nonempty) (hb : B.Nonempty)
    {R M T : Type*} [Fintype R] [Fintype M] [Fintype T] [DecidableEq M] [DecidableEq T]
    {P : OneWay (Finset (Fin m)) (Finset (Fin m)) R M T}
    (hP : P.Exact (L.response p W)) :
    (L.patterns W).card ≤ min (Fintype.card M ^ 2) (Fintype.card M * Fintype.card T) := by
  choose X hX using L.representative W
  rw [← Fintype.card_coe]
  apply hP.row_packing X
  intro i j he
  exact Subtype.ext ((hX i).symm.trans (((L.row_equiv p W ha hb _ _).mp he).trans (hX j)))

lemma mixed_endpoints {S : Finset (Fin (m*m))}
    (ha : ∀ i ∈ A, finProdFinEquiv (p.val,L.perm i) ∈ S)
    (hb : ∀ j ∈ B, finProdFinEquiv (j,L.perm p.val) ∉ S)
    (X Y X' Y' : Finset (Fin m)) :
    mix S (L.endpoints p W X Y) (L.endpoints p W X' Y') = L.endpoints p W X Y' := by
  funext e
  obtain ⟨⟨r,q⟩,rfl⟩ := finProdFinEquiv.surjective e
  apply Bool.eq_iff_iff.mpr
  rw [mix]
  split
  · rename_i h
    have he : ¬(r ∈ B ∧ q = L.perm p.val) := fun h' => hb r h'.1 (h'.2 ▸ h)
    rw [L.endpoints_iff,L.endpoints_iff,arc,arc]
    split <;> tauto
  · rename_i h
    have he : ¬(r = p.val ∧ L.perm.symm q ∈ A) := by
      rintro ⟨hr,hq⟩
      apply h
      simpa [hr] using ha _ hq
    rw [L.endpoints_iff,L.endpoints_iff,arc,arc]
    split <;> tauto

theorem bandwidth {S : Finset (Fin (m*m))}
    (hA : A.Nonempty) (hB : B.Nonempty)
    (ha : ∀ i ∈ A, finProdFinEquiv (p.val,L.perm i) ∈ S)
    (hb : ∀ j ∈ B, finProdFinEquiv (j,L.perm p.val) ∉ S)
    {σ : Signature} {I : Interpretation σ Bool} {C : Circuit σ (m*m) 1} (K : DAGCut C S)
    (hc : ∀ X Y, C.eval I (L.endpoints p W X Y) 0 = L.response p W X Y) :
    (L.patterns W).card ≤ 2^K.bandwidth := by
  choose X hX using L.representative W
  let input := fun i : ↥(L.patterns W) => L.endpoints p W (X i) i.valᶜ
  let msg := fun i => (K.sent I true (input i),K.sent I false (input i))
  have hsub (i j) (h : msg i = msg j) : i.val ⊆ j.val := by
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    have hh : K.reply I true (input i) (K.sent I false (input j)) = K.sent I true (input j) :=
      by rw [← h₂,← h₁]; exact K.reply_sent I (input i) true
    have hg := K.reply_sent I (input j) false
    have hmix := (K.crossing I (input i) (input j) _ _ hh hg).2.2.trans
      (K.crossing I (input j) (input j) _ _ (K.reply_sent I (input j) true) hg).2.2.symm
    unfold input at hmix
    rw [L.mixed_endpoints p W ha hb,L.mixed_endpoints p W ha hb,hc,hc] at hmix
    have he : L.response p W (X i) j.valᶜ = false := by
      rw [hmix,L.rejects _ _ hA hB,hX]
      exact disjoint_compl_right
    rw [L.rejects _ _ hA hB,hX] at he
    exact fun e hi => by_contra fun hn => disjoint_left.mp he hi (mem_compl.mpr hn)
  have hinj : Function.Injective msg := fun i j h =>
    Subtype.ext (Subset.antisymm (hsub _ _ h) (hsub _ _ h.symm))
  simpa only [DAGCut.Message,DAGCut.bandwidth,Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_coe,pow_add] using Fintype.card_le_of_injective msg hinj

end QGCT.Quantum.Pivot.Layout
