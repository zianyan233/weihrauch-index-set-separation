import Productive

/-!
The same finite reader handles both directions.  B and A compute a
graph-input index and a candidate-program input.  Only a local match
at this single query is needed, not a program for the whole oracle.
-/
namespace D25131
noncomputable section

abbrev PairMap := ℕ × ℕ → ℕ

def MatchAt (B A : PairMap) (p : Baire) (x y : ℕ) : Prop :=
  ∃ h, y ∈ φ h (A (x,h)) ∧ p (Nat.pair (B (x,h)) y) = 1

/-- s encodes the candidate program, simulation time and arbitrary
padding.  The last component lets us bound the oracle use by s. -/
def attempt (B A : PairMap) (p : Baire) (x s : ℕ) : Option ℕ :=
  let h := s.unpair.1.unpair.1
  let t := s.unpair.1.unpair.2
  (U t h (A (x,h))).bind fun y =>
    let k := Nat.pair (B (x,h)) y
    if k < s then if p k = 1 then some y else none else none

theorem attempt_sound {B A : PairMap} {p : Baire} {x s y : ℕ}
    (h : attempt B A p x s = some y) : MatchAt B A p x y := by
  unfold attempt at h
  dsimp only at h
  cases hu : U s.unpair.1.unpair.2 s.unpair.1.unpair.1 (A (x,s.unpair.1.unpair.1)) with
  | none => simp [hu] at h
  | some a =>
    rw [hu,Option.bind_some] at h
    split at h
    · split at h
      · cases h
        exact ⟨_,seen (show y ∈ U _ _ _ from hu),by assumption⟩
      · contradiction
    · contradiction

theorem attempt_complete {B A : PairMap} {p : Baire} {x y : ℕ}
    (h : MatchAt B A p x y) : ∃ s, attempt B A p x s = some y := by
  obtain ⟨f,hf,hp⟩ := h
  obtain ⟨t,ht⟩ := appears hf
  let k := Nat.pair (B (x,f)) y
  let s := Nat.pair (Nat.pair f t) (k+1)
  have hk : k < s := Nat.right_le_pair (Nat.pair f t) (k+1)
  have he : U t f (A (x,f)) = some y := ht
  exact ⟨s,by simp [attempt,s,he,hp,show Nat.pair (B (x,f)) y <
    Nat.pair (Nat.pair f t) (k+1) from hk]⟩

theorem cAttempt {α : Type} [Primcodable α] {B A : PairMap}
    {p : α → Baire} {x s : α → ℕ}
    (hB : Primrec B) (hA : Primrec A) (hp : Computable₂ p)
    (hx : Computable x) (hs : Computable s) :
    Computable fun i => attempt B A (p i) (x i) (s i) := by
  let h := fun i => (s i).unpair.1.unpair.1
  have hh : Computable h := Computable.fst.comp (Computable.unpair.comp
    (Computable.fst.comp (Computable.unpair.comp hs)))
  have ht := Computable.snd.comp (Computable.unpair.comp
    (Computable.fst.comp (Computable.unpair.comp hs)))
  unfold attempt
  dsimp only
  apply Computable.option_bind (cU ht hh (hA.to_comp.comp (hx.pair hh)))
  have hk : Computable (fun z : α × ℕ => Nat.pair (B (x z.1,h z.1)) z.2) :=
    Primrec₂.natPair.to_comp.comp ((hB.to_comp.comp (hx.pair hh)).comp
      Computable.fst) Computable.snd
  have he := Primrec.eq.decide.to_comp.comp (hp.comp Computable.fst hk) (Computable.const 1)
  have hl := Primrec.nat_lt.decide.to_comp.comp hk (hs.comp Computable.fst)
  exact (Computable.cond hl (Computable.cond he
    (Primrec.option_some.to_comp.comp Computable.snd) (Computable.const none))
      (Computable.const none)).of_eq fun i => by simp [h,Bool.cond_decide]

def extend (l : List ℕ) (i : ℕ) : ℕ := (l[i]?).getD 0

lemma attempt_pref (B A : PairMap) (p : Baire) (x : ℕ) {s t : ℕ} (h : s < t) :
    attempt B A (extend (pref p t)) x s = attempt B A p x s := by
  unfold attempt
  dsimp only
  cases U s.unpair.1.unpair.2 s.unpair.1.unpair.1 (A (x,s.unpair.1.unpair.1)) with
  | none => rfl
  | some a =>
    simp only [Option.bind_some]
    split
    · next hi => simp [extend,pref,List.getElem?_range (lt_trans hi h)]
    · rfl

theorem attempt_scan_pref (B A : PairMap) (p : Baire) (x t : ℕ) :
    scan (attempt B A (extend (pref p t)) x) t =
    scan (attempt B A p x) t := by
  suffices ∀ u ≤ t, scan (attempt B A (extend (pref p t)) x) u =
      scan (attempt B A p x) u from this t le_rfl
  intro u hu
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [scan_succ,scan_succ,ih (by omega),attempt_pref B A p x (by omega)]

lemma scan_sound {w : ℕ → Option ℕ} {b y : ℕ} (h : scan w b = some y) :
    ∃ s, w s = some y := by
  induction b with
  | zero => contradiction
  | succ b ih =>
    rw [scan_succ] at h
    cases hw : scan w b with
    | none =>
      rw [hw] at h
      exact ⟨b,h⟩
    | some a =>
      rw [hw] at h
      exact ih (by simpa [hw] using h)

lemma scan_complete {w : ℕ → Option ℕ} {s y : ℕ} (h : w s = some y) :
    ∃ a, scan w (s+1) = some a := by
  rw [scan_succ,h]
  cases scan w s with
  | none => exact ⟨_,rfl⟩
  | some a => exact ⟨a,rfl⟩

theorem matching_row {B A : PairMap} {p : Baire}
    (hB : Primrec B) (hA : Primrec A) (hp : Computable p)
    (he : ∀ x, ∃ y, MatchAt B A p x y) :
    ∃ f : Baire, Computable f ∧ (∀ x, MatchAt B A p x (f x)) ∧
      ∀ x, ∃ s, scan (attempt B A p x) s = some (f x) := by
  have hex (x) : ∃ a s, scan (attempt B A p x) s = some a := by
    obtain ⟨y,hy⟩ := he x
    obtain ⟨s,hs⟩ := attempt_complete hy
    obtain ⟨a,ha⟩ := scan_complete hs
    exact ⟨a,_,ha⟩
  choose f hf using hex
  refine ⟨f,?_,?_,hf⟩
  · have hr : Partrec (fun x => Nat.rfindOpt (scan (attempt B A p x))) := by
      apply Partrec.rfindOpt
      exact cScan (cAttempt hB hA (hp.comp Computable.snd)
        (Computable.fst.comp Computable.fst) Computable.snd) Computable.snd
    refine hr.of_eq ?_
    intro x
    apply Part.eq_some_iff.mpr
    apply (Nat.rfindOpt_mono (f := scan (attempt B A p x))
      (fun {_ _ _} ht hs => scan_stays hs ht)).mpr
    exact hf x
  · intro x
    obtain ⟨_,hs⟩ := hf x
    obtain ⟨_,ha⟩ := scan_sound hs
    exact attempt_sound ha

def matchingReader (B A C : PairMap) : Reader := fun _ i l =>
  (scan (attempt B A (extend l) i.unpair.1) l.length).map fun y =>
    if C (i.unpair.1,y) = i.unpair.2 then 1 else 0

theorem cMatchScan {B A : PairMap} (hB : Primrec B) (hA : Primrec A) :
    Computable (fun z : (ℕ × ℕ) × List ℕ =>
      scan (attempt B A (extend z.2) z.1.2.unpair.1) z.2.length) := by
  have hl : Computable (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => z.1.2) :=
    Computable.snd.comp Computable.fst
  have he : Computable₂ (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => extend z.1.2) :=
    Computable.option_getD (Computable.list_getElem?.comp
      (hl.comp Computable.fst) Computable.snd) (Computable.const 0)
  have hx : Computable (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => z.1.1.2.unpair.1) :=
    Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp
       (Computable.fst.comp Computable.fst)))
  have hstep : Computable₂ (fun z : (ℕ × ℕ) × List ℕ =>
      attempt B A (extend z.2) z.1.2.unpair.1) := cAttempt hB hA he hx Computable.snd
  exact cScan hstep (Computable.list_length.comp Computable.snd)

theorem cMatchOut {C : PairMap} (hC : Primrec C) :
    Computable₂ (fun z : (ℕ × ℕ) × List ℕ => fun y : ℕ =>
      if C (z.1.2.unpair.1,y) = z.1.2.unpair.2 then 1 else 0) := by
  have hI : Computable (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => z.1.1.2.unpair) :=
    Computable.unpair.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have hk : Computable (fun z : ((ℕ × ℕ) × List ℕ) × ℕ => C (z.1.1.2.unpair.1,z.2)) :=
    hC.to_comp.comp ((Computable.fst.comp hI).pair Computable.snd)
  have hy := Computable.snd.comp hI
  exact (Computable.cond (Primrec.eq.decide.to_comp.comp hk hy)
      (Computable.const 1) (Computable.const 0)).of_eq fun x => by simp [Bool.cond_decide]

theorem matching_comp {B A C : PairMap} (hB : Primrec B) (hA : Primrec A)
    (hC : Primrec C) : ReaderComp (matchingReader B A C) :=
  Computable.option_map (cMatchScan hB hA) (cMatchOut hC)

theorem matching_correct {B A C : PairMap} {p f : Baire} (n : ℕ)
    (h : ∀ x, ∃ s, scan (attempt B A p x) s = some (f x)) :
    Produces (matchingReader B A C) n p (graph fun x => C (x,f x)) := by
  have eq (i t : ℕ) :
      matchingReader B A C n i (pref p t) =
        (scan (attempt B A p i.unpair.1) t).map
          (fun y => if C (i.unpair.1,y) = i.unpair.2 then 1 else 0) := by
    have ht : (pref p t).length = t := by simp [pref]
    simp only [matchingReader,ht,attempt_scan_pref]
  constructor
  · intro i
    obtain ⟨s,hs⟩ := h i.unpair.1
    exact ⟨s,by rw [eq,hs]; rfl⟩
  · intro i t y hy
    obtain ⟨s,hs⟩ := h i.unpair.1
    have hst : scan (attempt B A p i.unpair.1) (max s t) = some (f i.unpair.1) :=
      scan_stays hs (le_max_left _ _)
    rw [eq] at hy
    cases he : scan (attempt B A p i.unpair.1) t with
    | none => simp [he] at hy
    | some v =>
      have hv : f i.unpair.1 = v := Option.some.inj
        (hst.symm.trans (scan_stays he (le_max_right _ _)))
      rw [he,← hv] at hy
      exact (Option.some.inj hy).symm

#print axioms D25131.matching_row
#print axioms D25131.matching_comp
#print axioms D25131.matching_correct
end
end D25131
