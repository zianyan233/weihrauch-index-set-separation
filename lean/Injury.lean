import Challenge

namespace D25131
noncomputable section

abbrev Strategy := ℕ → ℕ → ℕ
abbrev Alarm := Snap → ℕ → ℕ

def grow (E : Alarm) (p : Snap) (h t : ℕ) : Snap :=
  ((test p h (E p h) t).map fun g => (t,g)).getD p

theorem pGrow {α : Type} [Primcodable α] {p : α → Snap} {h t : α → ℕ} {E : Alarm}
    (hE : Primrec₂ E) (hp : Primrec p) (hh : Primrec h) (ht : Primrec t) :
    Primrec fun a => grow E (p a) (h a) (t a) :=
  Primrec.option_getD.comp
    (Primrec.option_map (pTest hp hh (hE.comp hp hh) ht)
      (((ht.comp Primrec.fst).pair Primrec.snd).to₂)) hp

theorem cGrow {α : Type} [Primcodable α] {p : α → Snap} {h t : α → ℕ} {E : Alarm}
    (hE : Primrec₂ E) (hp : Computable p) (hh : Computable h) (ht : Computable t) :
    Computable fun a => grow E (p a) (h a) (t a) := by
  have hr : Primrec (fun a : (Snap × ℕ) × ℕ => grow E a.1.1 a.1.2 a.2) :=
    pGrow hE (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact hr.to_comp.comp ((hp.pair hh).pair ht)

theorem grow_ext (E : Alarm) (p : Snap) (h t : ℕ) : Ext p (grow E p h t) := by
  unfold grow
  cases hx : test p h (E p h) t with
  | none => exact Ext.refl _
  | some g => exact (test_spec.mp (show g ∈ test p h (E p h) t from hx)).2

theorem grow_mono (E : Alarm) (p : Snap) (h : ℕ) {s t : ℕ} (ht : s ≤ t) :
    Ext (grow E p h s) (grow E p h t) := by
  cases hx : test p h (E p h) s with
  | none => simpa [grow,hx] using grow_ext E p h t
  | some g =>
    have hx' : test p h (E p h) t = some g :=
      test_mono ht (show g ∈ test p h (E p h) s from hx)
    simp only [grow,hx,hx',Option.map_some,Option.getD_some]
    exact fun _ _ hy => later ht hy

/-- The phase base is frozen as long as the guess is unchanged.
At a change it is replaced by the previous finite snapshot. -/
def base (E : Alarm) (A : Strategy) (n t : ℕ) : Snap :=
  Nat.rec (motive := fun _ => Snap) (0,0)
    (fun i p => if A n (i+1) = A n i then p else grow E p (A n i) i) t

def stage (E : Alarm) (A : Strategy) (n t : ℕ) : Snap :=
  grow E (base E A n t) (A n t) t

theorem base_succ (E : Alarm) (A : Strategy) (n i : ℕ) :
    base E A n (i+1) = if A n (i+1) = A n i then base E A n i else stage E A n i := rfl

theorem cBase {E : Alarm} {A : Strategy} (hE : Primrec₂ E) (hA : Computable₂ A) :
    Computable₂ (base E A) := by
  let step := fun w : ℕ × ℕ => fun u : ℕ × Snap =>
    if A w.1 (u.1 + 1) = A w.1 u.1 then u.2 else grow E u.2 (A w.1 u.1) u.1
  have hs : Computable₂ step := by
    let W := (ℕ × ℕ) × (ℕ × Snap)
    have n : Computable (fun a : W => a.1.1) := Computable.fst.comp Computable.fst
    have i : Computable (fun a : W => a.2.1) := Computable.fst.comp Computable.snd
    have p : Computable (fun a : W => a.2.2) := Computable.snd.comp Computable.snd
    have b := Primrec.eq.decide.to_comp.comp
      (hA.comp n (Computable.succ.comp i)) (hA.comp n i)
    exact (Computable.cond b p (cGrow hE p (hA.comp n i) i)).of_eq
      fun a => by simp [step,Bool.cond_decide]
  exact Computable.nat_rec Computable.snd (Computable.const (0,0)) hs

theorem cStage {E : Alarm} {A : Strategy} (hE : Primrec₂ E) (hA : Computable₂ A) :
    Computable₂ (stage E A) :=
  cGrow hE (cBase hE hA) hA Computable.snd

theorem stage_step (E : Alarm) (A : Strategy) (n t : ℕ) :
    Ext (stage E A n t) (stage E A n (t+1)) := by
  unfold stage
  rw [base_succ]
  by_cases he : A n (t+1) = A n t
  · rw [if_pos he,he]
    exact grow_mono _ _ _ (Nat.le_succ t)
  · rw [if_neg he]
    exact grow_ext _ _ _ _

theorem stage_mono (E : Alarm) (A : Strategy) (n : ℕ) {s t : ℕ} (ht : s ≤ t) :
    Ext (stage E A n s) (stage E A n t) := by
  induction ht with
  | refl => exact Ext.refl _
  | step _ ih => exact ih.trans (stage_step E A n _)

theorem base_stable {E : Alarm} {A : Strategy} {n T h : ℕ}
    (ha : ∀ t ≥ T, A n t = h) {t : ℕ} (ht : T ≤ t) :
    base E A n t = base E A n T := by
  induction ht with
  | refl => rfl
  | step hy ih =>
    rw [base_succ,if_pos ((ha _ (Nat.le.step hy)).trans (ha _ hy).symm),ih]

def united (E : Alarm) (A : Strategy) (n x : ℕ) : Part ℕ :=
  Nat.rfindOpt fun t => read (stage E A n t) x

theorem rUnion {E : Alarm} {A : Strategy} (hE : Primrec₂ E) (hA : Computable₂ A) :
    Partrec₂ (united E A) := by
  unfold Partrec₂ united
  apply Partrec.rfindOpt
  have r : Computable (fun a : (ℕ × ℕ) × ℕ => stage E A a.1.1 a.2) :=
    (cStage hE hA).comp (Computable.fst.comp Computable.fst) Computable.snd
  exact cU (Computable.fst.comp r) (Computable.snd.comp r)
    (Computable.snd.comp Computable.fst)

theorem mem_union {E : Alarm} {A : Strategy} {n x y : ℕ} :
    y ∈ united E A n x ↔ ∃ t, y ∈ read (stage E A n t) x :=
  Nat.rfindOpt_mono (f := fun t => read (stage E A n t) x)
    (fun {_ _ _} ht => stage_mono E A n ht x _)

theorem frozen_inside {E : Alarm} {A : Strategy} {n : ℕ}
    (hn : φ n = united E A n) (T : ℕ) : Inside (base E A n T) n := by
  intro x y hy
  rw [hn]
  exact mem_union.mpr ⟨T,grow_ext E _ (A n T) T x y hy⟩

theorem union_copies {E : Alarm} {A : Strategy} {n T h s g : ℕ}
    (ha : ∀ t ≥ T, A n t = h)
    (hg : g ∈ test (base E A n T) h (E (base E A n T) h) s) :
    united E A n = φ g := by
  have hs (t : ℕ) (ht : T ≤ t) (ht' : s ≤ t) : stage E A n t = (t,g) := by
    have he : test (base E A n T) h (E (base E A n T) h) t = some g := test_mono ht' hg
    simp only [stage,base_stable ha ht,ha t ht,grow,he,Option.map_some,Option.getD_some]
  funext x
  apply Part.ext
  intro y
  rw [mem_union]
  constructor
  · rintro ⟨t,ht⟩
    let u := max t (max T s)
    have h' := stage_mono E A n (show t ≤ u from le_max_left _ _) x y ht
    rw [hs u (by unfold u; omega) (by unfold u; omega)] at h'
    exact seen h'
  · intro hy
    obtain ⟨t,ht⟩ := appears hy
    let u := max t (max T s)
    refine ⟨u,?_⟩
    rw [hs u (by unfold u; omega) (by unfold u; omega)]
    exact later (le_max_left _ _) ht

theorem no_direct : ¬ LimitIndex Direct := by
  rintro ⟨A,hA,hgood⟩
  obtain ⟨E,hE,hiff⟩ := challenge
  obtain ⟨n,hn⟩ := fixed (rUnion hE hA)
  obtain ⟨h,⟨f,hf,hprog⟩,T,ha⟩ := hgood n
  let p := base E A n T
  let e := E p h
  have hg : f e ∈ φ h e := Part.eq_some_iff.mp (hprog e)
  have he : K e := by
    by_contra hx
    have hh : Inside p (f e) := by
      intro x y hxy
      rw [(hf.2.2 e).mpr hx]
      exact frozen_inside hn T x y hxy
    obtain ⟨t,ht⟩ := test_complete hg hh
    exact hx ((hiff p h).mpr ⟨t,f e,ht⟩)
  obtain ⟨t,g,ht⟩ := (hiff p h).mp he
  have eg : g = f e := Part.mem_unique (seen (test_spec.mp ht).1) hg
  have eqn : φ (f e) = φ n := by
    rw [← eg,hn]
    exact (union_copies ha ht).symm
  exact ((hf.2.2 e).mp eqn) he

#print axioms D25131.no_direct
end
end D25131
