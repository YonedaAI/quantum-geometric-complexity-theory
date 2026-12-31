module

public import QGCT.Quantum.CanopyCrown

/-!
# Deleting one assignment forbids return to a complementary reader
-/

@[expose] public section

noncomputable section

open Finset Cslib Cslib.Circuits Cslib.Circuits.Boolean
open QGCT.Quantum.Components

open QGCT.Quantum.Guard QGCT.Quantum.Scope

namespace QGCT.Quantum.Residual

namespace Frame

variable {n k K P : ℕ} {C : Circuit signature n 1} {A X : Finset (Fin n)}
    {π : BitString n → Prop} {D : Frame C A π} {i j : Fin n} {x y z : BitString n}
    {g h q u v : Fin C.size} {p w : Wire n C.size} {b c : Bool}

open scoped Classical

variable {Y Z H : Finset (Fin C.size)}

variable {S T : Finset (Fin n)} {d e : ℕ} {f : Form (Wire n C.size)}


variable {U V L M : Finset (Fin C.size)} {X' : Finset (Fin n)}
    {r s t l : Fin C.size}
variable {ρ : ℕ} {J B : Finset (Fin C.size)}

namespace Crown

variable (a : D.Dense k P X Y ρ) (F : D.Crown k P X Y ρ g b T U J)

include F a

omit F a in
private lemma pass (b x y : Bool) (h : x = b → y = b) :
    operation (!b) x y = x := by
  cases b <;> cases x <;> simp_all [operation]

omit F a in
private lemma fix (b x y : Bool) (h : x = b → y = !b) :
    operation (!b) x y = !b := by
  cases b <;> cases x <;> simp_all [operation]

/-- If q is fixed once every leaf is controlled, q cannot enter an
opposite reader above the root. Erase just that reader's own label,
which either turns the reader into a copy or forces its value. -/
lemma no_return (hg : g < h) (hh : h ∈ D.exits q)
    (hf : D.FixedAt P T b d (.gate q) c) (hd : d ≤ 22) :
    h ∉ D.marks T := by
  intro hm
  obtain ⟨i,hi,hr⟩ := mem_biUnion.mp hm
  obtain ⟨r,hu,w,he⟩ := F.leaves _ hi
  have ht : D.Twins i r h := ⟨he.left,hr,((F.linked.le _ hu).trans_lt hg).ne⟩
  have hs := (mem_sdiff.mp (F.labels hi)).1
  obtain ⟨_,hp⟩ := a.other hs ht he
  obtain ⟨f,h₂⟩ := a.two (safe_reader hs hr).clear.mass hr hh (by simp)
  obtain rfl : f = !b := h₂.bit hp
  have hv := (hf.except i).join (h₂.value a.toRules (T.erase i) b)
  have hw := hv.scaled (e:=12) (by omega)
  apply F.no_save a hi hg hr
  by_cases hc : c = b
  · subst c
    refine Saved.copy hr (hw.map ?_) (by decide)
    intro x hx
    exact hx.2.trans (pass b (x i) _ hx.1)
  have hc' : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  refine Saved.fixed (c:=!b) (hw.map ?_) (by decide)
  intro x hx
  exact hx.2.trans (fix b (x i) _ hx.1)

lemma extra (hg : g < h) (hs : D.Clear Y h) (hh : h ∈ D.exits q)
    (hf : D.FixedAt P T b d (.gate q) c) (hd : d ≤ 22) :
    h ∈ D.paid (2*P) Y T b \ (D.marks T ∪ J) :=
  mem_sdiff.mpr ⟨a.forced hs hh hf hd,notMem_union.mpr ⟨F.no_return a hg hh hf hd,
    fun u => hg.not_ge (F.linked.le _ (F.internal u))⟩⟩

lemma pays (hh : h ∈ D.exits g) :
    h ∈ D.paid (2*P) Y T b \ (D.marks T ∪ J) :=
  F.extra a (exit_lt hh) (F.safe.step hh).clear hh F.full (F.short_cost.trans (by decide))

theorem single_user (hh : h ∈ D.exits g) : D.exits g = {h} := by
  apply Subset.antisymm _ (singleton_subset_iff.mpr hh)
  exact fun _ hq => mem_singleton.mpr
    (card_le_one.mp (F.one a) _ (F.pays a hq) _ (F.pays a hh))

lemma blocks (hh : h ∈ D.exits g) (hf : D.FixedAt P T b d (.gate h) c)
    (hd : d ≤ 22) : False := by
  have hs := F.safe.step hh
  obtain ⟨q,hq⟩ := a.exit hs.clear
  have hp := F.extra a ((exit_lt hh).trans (exit_lt hq)) (hs.step hq).clear hq hf hd
  exact (exit_lt hq).ne (card_le_one.mp (F.one a) _ (F.pays a hh) _ hp)

theorem continues (hh : h ∈ D.exits g) : ∃ w, D.Pair h (!b) (.gate g) w := by
  have hs := F.safe.step hh
  have hc := F.short_cost
  rcases a.branch hs.clear.mass hh with e | ⟨r,w,e⟩
  · exact (F.blocks a hh (flip a.toRules hs.live e F.full) (by omega)).elim
  by_cases hr : r = b
  · subst r
    exact (F.blocks a hh (e.force a.toRules F.full) (by omega)).elim
  exact ⟨w,by rw [show (!b) = r by cases b <;> cases r <;> simp_all];exact e⟩

lemma only_exit : D.exits g = {D.only g} := by
  obtain ⟨q,hq⟩ := a.exit F.safe.clear
  simp [only,F.single_user a hq]

end Crown

end Frame
end QGCT.Quantum.Residual
