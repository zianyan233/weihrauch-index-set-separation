import Separation

/-!
Graph conventions for the first question of Dagstuhl 25131, §4.5.
W_e is the domain of φ_e.  We prove the two reductions with input-blind
postprocessors.  Even a partial single-valued productive graph with
computable characteristic function is enough in the reverse direction.
-/
namespace D25131
noncomputable section

def WE (e y : ℕ) : Prop := (φ e y).Dom

def Productive (n : ℕ) (p : Baire) : Prop :=
  ∀ e, (∀ b, WE e b → φ b = φ n) → φ (p e) = φ n ∧ ¬ WE e (p e)

def IndProd (n : ℕ) (g : Baire) : Prop :=
  ∃ p : Baire, Computable p ∧ Productive n p ∧ g = graph p

def SharpProd (n : ℕ) (g : Baire) : Prop :=
  ∃ p : Baire, Computable p ∧ Function.Injective p ∧
     (∀ e, φ (p e) = φ n ↔ ¬ WE e (p e)) ∧ g = graph p

def LooseProd (n : ℕ) (g : Baire) : Prop :=
  Computable g ∧ (∀ k, g k = 0 ∨ g k = 1) ∧
  (∀ e a b, g (Nat.pair e a) = 1 → g (Nat.pair e b) = 1 → a = b) ∧
  ∀ e, (∀ b, WE e b → φ b = φ n) →
    ∃ b, g (Nat.pair e b) = 1 ∧ φ b = φ n ∧ ¬ WE e b

def Blind (P Q : Problem) : Prop :=
  ∃ r : Reader, ReaderComp r ∧ (∀ n i l, r n i l = r 0 i l) ∧
    ∀ n p, Q n p → ∃ q, P n q ∧ Produces r n p q

theorem Blind.ordinary {P Q : Problem} (h : Blind P Q) : WRed P Q := by
  obtain ⟨r,hr,_,h⟩ := h
  exact ⟨id,Computable.id,r,hr,h⟩

theorem Blind.strengthen {P Q P' Q' : Problem} (h : Blind P Q)
    (a : ∀ n p, P n p → P' n p) (b : ∀ n p, Q' n p → Q n p) : Blind P' Q' := by
  obtain ⟨r,hr,hc,h⟩ := h
  refine ⟨r,hr,hc,fun n p hp => ?_⟩
  obtain ⟨q,hq,ho⟩ := h n p (b n p hp)
  exact ⟨q,a n q hq,ho⟩

theorem sharp_prod (n : ℕ) (g : Baire) (h : SharpProd n g) : IndProd n g := by
  obtain ⟨p,hp,_,he,rfl⟩ := h
  refine ⟨p,hp,fun e hw => ?_,rfl⟩
  have hn : ¬ WE e (p e) := fun x => (he e).mp (hw _ x) x
  exact ⟨(he e).mpr hn,hn⟩

theorem prod_loose (n : ℕ) (g : Baire) (h : IndProd n g) : LooseProd n g := by
  obtain ⟨p,hp,he,rfl⟩ := h
  refine ⟨graph_computable hp,?_,?_,?_⟩
  · intro k
    unfold graph
    split <;> simp
  · intro e a b ha hb
    simp [graph] at ha hb
    exact ha.symm.trans hb
  · intro e hw
    exact ⟨p e,by simp [graph],he e hw⟩

def Padding (C : ℕ × ℕ → ℕ) : Prop :=
  Primrec C ∧ Function.Injective C ∧ ∀ e a, φ (C (e,a)) = φ a

theorem padding_exists : ∃ C, Padding C := by
  have hh : Partrec₂ (fun b : ℕ × ℕ => fun x => φ b.2 x) :=
    rφ (Computable.snd.comp Computable.fst) Computable.snd
  obtain ⟨C,hC,hi,he⟩ := compile hh
  exact ⟨C,hC,hi,fun e a => he (e,a)⟩

/-- No fixed point oracle: the input z is the diagonal halting argument. -/
theorem trigger_exists (C : ℕ × ℕ → ℕ) (hc : Primrec C) :
    ∃ Z : ℕ × ℕ → ℕ, Primrec Z ∧ ∀ e h,
       K (Z (e,h)) ↔ ∃ y ∈ φ h (Z (e,h)), WE e (C (e,y)) := by
  let F := fun a : ℕ × ℕ => fun z => (φ a.2 z).bind fun y => φ a.1 (C (a.1,y))
  have hh : Partrec₂ F := by
    unfold F Partrec₂
    apply (rφ (Computable.snd.comp Computable.fst) Computable.snd).bind
    have e : Computable (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    exact rφ e (hc.to_comp.comp (e.pair Computable.snd))
  obtain ⟨Z,hZ,_,he⟩ := compile hh
  refine ⟨Z,hZ,fun e h => ?_⟩
  unfold K
  rw [he]
  simp only [F,WE,Part.dom_iff_mem,Part.mem_bind_iff]
  constructor
  · rintro ⟨_,y,hy,b⟩
    exact ⟨y,hy,_,b⟩
  · rintro ⟨y,hy,b,hb⟩
    exact ⟨b,y,hy,hb⟩

/-- W_E contains just the matching value if x halts and the candidate
terminates, and is empty otherwise. -/
theorem singleton_exists :
    ∃ E : ℕ × ℕ → ℕ, Primrec E ∧ ∀ x h y,
      WE (E (x,h)) y ↔ K x ∧ y ∈ φ h (Nat.pair h x) := by
  let F := fun a : ℕ × ℕ => fun y => Nat.rfindOpt fun t =>
    if U t a.1 a.1 = none then none else
      if U t a.2 (Nat.pair a.2 a.1) = some y then some 0 else none
  have hh : Partrec₂ F := by
    unfold F Partrec₂
    apply Partrec.rfindOpt
    apply Primrec₂.to_comp
    have x : Primrec (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have h : Primrec (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.1.2) :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have y : Primrec (fun a : ((ℕ × ℕ) × ℕ) × ℕ => a.1.2) :=
      Primrec.snd.comp Primrec.fst
    exact Primrec.ite (Primrec.eq.comp (pU Primrec.snd x x) (Primrec.const none))
      (Primrec.const none) (Primrec.ite
        (Primrec.eq.comp (pU Primrec.snd h (Primrec₂.natPair.comp h x))
        (Primrec.option_some.comp y)) (Primrec.const (some 0)) (Primrec.const none))
  obtain ⟨E,hE,_,he⟩ := compile hh
  refine ⟨E,hE,fun x h y => ?_⟩
  unfold WE
  rw [he]
  unfold F
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨t,b,hb⟩
    by_cases hx : U t x x = none
    · simp [hx] at hb
    have hy : U t h (Nat.pair h x) = some y := by
      by_contra hne
      simp [hx,hne] at hb
    obtain ⟨_,ha⟩ := some_value hx
    exact ⟨(seen ha).1,seen (show y ∈ U t h (Nat.pair h x) from hy)⟩
  · rintro ⟨hx,hy⟩
    obtain ⟨b,hb⟩ := Part.dom_iff_mem.mp hx
    obtain ⟨t,ht⟩ := appears hb
    obtain ⟨s,hs⟩ := appears hy
    have h1 := nonempty (later (le_max_left t s) ht)
    have h2 : U (max t s) h (Nat.pair h x) = some y := later (le_max_right t s) hs
    exact ⟨max t s,0,by simp [h1,h2]⟩

#print axioms D25131.padding_exists
#print axioms D25131.trigger_exists
#print axioms D25131.singleton_exists
end
end D25131
