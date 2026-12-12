import Foundation

namespace D25131
noncomputable section

/-- This predicate need not be decidable uniformly. -/
def Witness (n e : ℕ) : Prop :=
  ∃ x, e ≤ x ∧ (φ n x).Dom ∧ (K e → U x e e ≠ none)

open scoped Classical in
def mode (n e : ℕ) : Bool := decide (Witness n e)

theorem mode_spec (n e : ℕ) : mode n e = true ↔ Witness n e := by
  classical
  simp [mode]

def Approx (n e t : ℕ) : Prop :=
  ∃ x < t, e ≤ x ∧ U t n x ≠ none ∧ (U t e e = none ∨ U x e e ≠ none)

open scoped Classical in
def bit (n e t : ℕ) : Bool := decide (Approx n e t)

theorem bit_spec (n e t : ℕ) : bit n e t = true ↔ Approx n e t := by
  classical
  simp [bit]

theorem pApprox {α : Type} [Primcodable α] {n e t : α → ℕ}
    (hn : Primrec n) (he : Primrec e) (ht : Primrec t) :
    PrimrecPred fun i => Approx (n i) (e i) (t i) := by
  unfold Approx
  apply pBoundEx ht
  have hi : Primrec (@Prod.fst ℕ α) := .fst
  have he' := he.comp (Primrec.snd (α := ℕ))
  have ht' := ht.comp (Primrec.snd (α := ℕ))
  have hn' := hn.comp (Primrec.snd (α := ℕ))
  exact (Primrec.nat_le.comp he' hi).and
    ((Primrec.eq.comp (pU ht' hn' hi) (Primrec.const none)).not.and
      ((Primrec.eq.comp (pU ht' he' he') (Primrec.const none)).or
        (Primrec.eq.comp (pU hi he' he') (Primrec.const none)).not))

theorem pBit {α : Type} [Primcodable α] {n e t : α → ℕ}
    (hn : Primrec n) (he : Primrec e) (ht : Primrec t) :
    Primrec fun i => bit (n i) (e i) (t i) := by
  classical
  exact (pApprox hn he ht).decide

theorem halt_stable (e : ℕ) : ∃ T, ∀ t ≥ T, (U t e e ≠ none ↔ K e) := by
  by_cases h : K e
  · obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp h
    obtain ⟨t,ht⟩ := appears hy
    exact ⟨t,fun s hs => ⟨fun _ => h,fun _ => nonempty (later hs ht)⟩⟩
  · exact ⟨0,fun t _ => ⟨fun ht => False.elim (ht (no_value h)),fun he => False.elim (h he)⟩⟩

theorem bit_limit (n e : ℕ) : ∃ T, ∀ t ≥ T, bit n e t = mode n e := by
  obtain ⟨T,hT⟩ := halt_stable e
  by_cases h : Witness n e
  · obtain ⟨x,hx,hd,hu⟩ := h
    obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨s,hs⟩ := appears hy
    refine ⟨max T (max (x+1) s),fun t ht => ?_⟩
    have hb : Approx n e t := by
      refine ⟨x,by omega,hx,nonempty (later (by omega : s ≤ t) hs),?_⟩
      exact or_iff_not_imp_left.mpr fun hte => hu ((hT t (by omega)).mp hte)
    exact ((bit_spec n e t).mpr hb).trans ((mode_spec n e).mpr ⟨x,hx,hd,hu⟩).symm
  · refine ⟨T,fun t ht => ?_⟩
    have hb : ¬ Approx n e t := by
      rintro ⟨x,_,hx,hd,hu⟩
      obtain ⟨y,hy⟩ := some_value hd
      exact h ⟨x,hx,(seen hy).1,fun hk => hu.resolve_left ((hT t ht).mpr hk)⟩
    have hu := mt (bit_spec n e t).mp hb
    have hv := mt (mode_spec n e).mp h
    exact (Bool.eq_false_iff.mpr hu).trans (Bool.eq_false_iff.mpr hv).symm

theorem finite_patch (k : ℕ) (b : ℕ → Bool) (d : Bool) (h : ∀ e ≥ k, b e = d) :
    Primrec b := by
  induction k generalizing b with
  | zero => exact (Primrec.const d).of_eq fun e => (h e (Nat.zero_le _)).symm
  | succ k ih =>
    let a (e : ℕ) := if e = k then d else b e
    have ha : Primrec a := by
      apply ih
      intro e he
      unfold a
      split
      · rfl
      · exact h e (by omega)
    refine (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const k))
      (Primrec.const (b k)) ha).of_eq ?_
    intro e
    by_cases he : e = k <;> simp [a,he]

/-- Despite the nonuniform case distinction, each individual row is
primitive recursive and therefore gives an allowed computable answer. -/
theorem row (n : ℕ) : Primrec (mode n) := by
  by_cases h : ∀ k, ∃ x, k ≤ x ∧ (φ n x).Dom
  · refine finite_patch 0 _ true ?_
    intro e _
    obtain ⟨T,hT⟩ := halt_stable e
    obtain ⟨x,hx,hd⟩ := h (max T e)
    exact (mode_spec n e).mpr ⟨x,by omega,hd,(hT x (by omega)).mpr⟩
  · obtain ⟨k,hk⟩ := not_forall.mp h
    refine finite_patch k _ false ?_
    intro e he
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨x,hx,hd,_⟩ := (mode_spec n e).mp ht
    exact hk ⟨x,he.trans hx,hd⟩

#print axioms D25131.bit_limit
#print axioms D25131.row
end
end D25131
