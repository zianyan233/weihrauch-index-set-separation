import Foundation

namespace D25131
noncomputable section

/-- A snapshot (t,g) is the bounded computation of g at stage t,
hence a finite partial function, not an unconditional promise about g. -/
abbrev Snap := ℕ × ℕ
def read (p : Snap) (x : ℕ) := U p.1 p.2 x

def Ext (p q : Snap) : Prop := ∀ x y, y ∈ read p x → y ∈ read q x
def Inside (p : Snap) (g : ℕ) : Prop := ∀ x y, y ∈ read p x → y ∈ φ g x

theorem Ext.trans {p q r : Snap} (a : Ext p q) (b : Ext q r) : Ext p r :=
  fun x y h => b x y (a x y h)
theorem Ext.refl (p : Snap) : Ext p p := fun _ _ h => h

theorem ext_test (p q : Snap) :
    Ext p q ↔ ∀ x < p.1, read p x = none ∨ read p x = read q x := by
  constructor
  · intro h x _
    cases he : read p x with
    | none => exact Or.inl rfl
    | some y => exact Or.inr (h x y he).symm
  · intro h x y hy
    have hx := h x (bounded hy)
    rw [← hx.resolve_left (nonempty hy)]
    exact hy

theorem pRead {α : Type} [Primcodable α] {f : α → Snap} {g : α → ℕ}
    (hf : Primrec f) (hg : Primrec g) : Primrec fun a => read (f a) (g a) :=
  pU (Primrec.fst.comp hf) (Primrec.snd.comp hf) hg

theorem pExt : PrimrecRel Ext := by
  have h : PrimrecPred fun a : Snap × Snap =>
      ∀ x < a.1.1, read a.1 x = none ∨ read a.1 x = read a.2 x := by
    apply pBoundAll (Primrec.fst.comp Primrec.fst)
    have i : Primrec (@Prod.fst ℕ (Snap × Snap)) := .fst
    have p := pRead (Primrec.fst.comp Primrec.snd) i
    have q := pRead (Primrec.snd.comp Primrec.snd) i
    exact (Primrec.eq.comp p (Primrec.const none)).or (Primrec.eq.comp p q)
  exact h.of_eq fun a => (ext_test a.1 a.2).symm

theorem inside_finite {p : Snap} {g : ℕ} (h : Inside p g) :
    ∃ N, ∀ t ≥ N, Ext p (t,g) := by
  have hp : ∀ i < p.1, ∃ N, ∀ t ≥ N, read p i = none ∨ read p i = read (t,g) i := by
    intro i _
    cases he : read p i with
    | none => exact ⟨0,fun _ _ => Or.inl rfl⟩
    | some y =>
      obtain ⟨s,hs⟩ := appears (h i y he)
      exact ⟨s,fun t ht => Or.inr (later ht hs).symm⟩
  obtain ⟨N,hN⟩ := finite_stable
    (P := fun i t => read p i = none ∨ read p i = read (t,g) i) _ hp
  exact ⟨N,fun t ht => (ext_test ..).mpr (hN t ht)⟩

open scoped Classical in
def test (p : Snap) (h e t : ℕ) : Option ℕ :=
  (U t h e).bind fun g => if Ext p (t,g) then some g else none

theorem pTest {α : Type} [Primcodable α] {p : α → Snap} {h e t : α → ℕ}
    (hp : Primrec p) (hh : Primrec h) (he : Primrec e) (ht : Primrec t) :
    Primrec fun i => test (p i) (h i) (e i) (t i) := by
  classical
  apply Primrec.option_bind (pU ht hh he)
  exact Primrec.ite (pExt.comp (hp.comp Primrec.fst)
    ((ht.comp Primrec.fst).pair Primrec.snd))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)

theorem test_spec {p : Snap} {h e t g : ℕ} :
    g ∈ test p h e t ↔ g ∈ U t h e ∧ Ext p (t,g) := by
  classical
  unfold test
  cases hu : U t h e with
  | none => simp
  | some k =>
    by_cases hh : Ext p (t,k)
    · simp [hh]
      rintro rfl
      exact hh
    · simp [hh]
      rintro rfl
      exact hh

theorem test_mono {p : Snap} {h e s t g : ℕ} (ht : s ≤ t) (hx : g ∈ test p h e s) :
    g ∈ test p h e t := by
  obtain ⟨hu,ha⟩ := test_spec.mp hx
  exact test_spec.mpr ⟨later ht hu,ha.trans (fun _ _ hy => later ht hy)⟩

theorem test_complete {p : Snap} {h e g : ℕ} (hg : g ∈ φ h e) (hf : Inside p g) :
    ∃ t, g ∈ test p h e t := by
  obtain ⟨s,hs⟩ := appears hg
  obtain ⟨t,ht⟩ := inside_finite hf
  exact ⟨max s t,test_spec.mpr ⟨later (le_max_left _ _) hs,ht _ (le_max_right _ _)⟩⟩

def challengeProgram (a : Snap × ℕ) (e : ℕ) : Part ℕ :=
  Nat.rfindOpt (test a.1 a.2 e)

theorem challenge :
    ∃ E : Snap → ℕ → ℕ, Primrec₂ E ∧
      ∀ p h, K (E p h) ↔ ∃ t g, g ∈ test p h (E p h) t := by
  have hr : Partrec₂ challengeProgram := by
    unfold Partrec₂ challengeProgram
    apply Partrec.rfindOpt
    apply Primrec₂.to_comp
    have a : Primrec (fun v : ((Snap × ℕ) × ℕ) × ℕ => v.1.1) := Primrec.fst.comp Primrec.fst
    exact pTest (Primrec.fst.comp a) (Primrec.snd.comp a)
      (Primrec.snd.comp Primrec.fst) Primrec.snd
  obtain ⟨C,hC,_,hc⟩ := compile hr
  refine ⟨fun p h => C (p,h), hC.to₂, ?_⟩
  intro p h
  rw [K,hc]
  exact Nat.rfindOpt_dom

#print axioms D25131.challenge
end
end D25131
