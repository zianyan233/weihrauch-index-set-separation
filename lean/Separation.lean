import Names
import Injury

/-!
Read every prefix length up to the current stage, stopping at the
first successful response. This avoids any unjustified consistency
assumption on the temporary, possibly invalid, approximate names.
-/
namespace D25131
noncomputable section

theorem cPref {α : Type} [Primcodable α] {p : α → Baire} {k : α → ℕ}
    (hp : Computable₂ (fun a x => p a x)) (hk : Computable k) :
    Computable fun a => pref (p a) (k a) := by
  let step := fun a : α => fun z : ℕ × List ℕ => z.2 ++ [p a z.1]
  have hr : Computable₂ step :=
    Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
  refine (Computable.nat_rec hk (Computable.const []) hr).of_eq ?_
  intro a
  induction k a with
  | zero => rfl
  | succ i ih =>
    change (Nat.rec (motive := fun _ => List ℕ) [] (fun y IH => step a (y, IH)) i) ++
      [p a i] = pref (p a) (i+1)
    rw [ih]
    simp [pref,List.range_succ]

def scan (w : ℕ → Option ℕ) (b : ℕ) : Option ℕ :=
  Nat.rec (motive := fun _ => Option ℕ) none (fun i a => a <|> w i) b

theorem cScan {α : Type} [Primcodable α] {w : α → ℕ → Option ℕ} {b : α → ℕ}
    (hw : Computable₂ w) (hb : Computable b) : Computable fun a => scan (w a) (b a) := by
  let step := fun a : α => fun z : ℕ × Option ℕ => z.2 <|> w a z.1
  have hh : Computable₂ step :=
    Primrec.option_orElse.to_comp.comp (Computable.snd.comp Computable.snd)
      (hw.comp Computable.fst (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec hb (Computable.const none) hh

theorem scan_succ (w : ℕ → Option ℕ) (b : ℕ) :
    scan w (b+1) = (scan w b <|> w b) := rfl

theorem scan_stays {w : ℕ → Option ℕ} {b t y : ℕ}
    (h : scan w b = some y) (ht : b ≤ t) : scan w t = some y := by
  induction ht with
  | refl => exact h
  | step _ ih => rw [scan_succ,ih]; rfl

theorem scan_found {w : ℕ → Option ℕ} {s y : ℕ} (hs : w s = some y)
    (h : ∀ i < s, ∀ v, w i = some v → v = y) : scan w (s+1) = some y := by
  rw [scan_succ,hs]
  have hh (k : ℕ) (hk : k ≤ s) : scan w k = none ∨ scan w k = some y := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [scan_succ]
      rcases ih (by omega) with e|e
      · rw [e]
        cases hh : w k with
        | none => exact Or.inl rfl
        | some v => rw [h k hk v hh]; exact Or.inr rfl
      · rw [e]
        exact Or.inr rfl
  rcases hh s le_rfl with e|e <;> rw [e] <;> rfl

def run (r : Reader) (n : ℕ) (p : Baire) (b : ℕ) : Option ℕ :=
  scan (fun i => r n 0 (pref p i)) b

theorem run_good {r : Reader} {n : ℕ} {p q : Baire}
    (h : Produces r n p q) : ∃ s, ∀ p' : Baire,
      (∀ i < s, p' i = p i) → ∀ t ≥ s, run r n p' t = some (q 0) := by
  obtain ⟨s,hs⟩ := h.1 0
  refine ⟨s+1,fun p' hp t ht => ?_⟩
  have hh (i : ℕ) (hi : i ≤ s) : pref p' i = pref p i := by
    apply List.map_congr_left
    intro j hj
    exact hp j (lt_trans (List.mem_range.mp hj) (Nat.lt_succ_of_le hi))
  apply scan_stays _ ht
  apply scan_found (s := s)
  · rw [hh s le_rfl]
    exact hs
  · intro i hi v hv
    rw [hh i hi.le] at hv
    exact h.2 0 i v hv

theorem limit_transfer {P : ℕ → ℕ → Prop} {Q : Problem}
    (hr : WRed (Named P) Q) (hq : LimitGraph Q) : LimitIndex P := by
  obtain ⟨k,hk,r,hc,hh⟩ := hr
  obtain ⟨B,hB,hq'⟩ := hq
  let w := fun a : ℕ × ℕ => fun i : ℕ => r a.1 0 (pref (B (k a.1) a.2) i)
  have hw : Computable₂ w := by
    have hlist : Computable fun v : (ℕ × ℕ) × ℕ =>
        pref (B (k v.1.1) v.1.2) v.2 := by
      refine cPref (α := (ℕ × ℕ) × ℕ) (k := fun v => v.2)
        (p := fun v => B (k v.1.1) v.1.2) ?_ Computable.snd
      have a : Computable fun z : ((ℕ × ℕ) × ℕ) × ℕ => z.1.1 :=
        Computable.fst.comp Computable.fst
      exact hB.comp (((hk.comp (Computable.fst.comp a)).pair
        (Computable.snd.comp a)).pair Computable.snd)
    unfold ReaderComp at hc
    have hN : Computable (fun a : (ℕ × ℕ) × ℕ => a.1.1) := Computable.fst.comp Computable.fst
    exact hc.comp ((hN.pair (Computable.const 0)).pair hlist)
  refine ⟨fun n t => (run r n (B (k n) t) t).getD 0,
    Computable.option_getD (cScan hw Computable.snd) (Computable.const 0),?_⟩
  intro n
  obtain ⟨p,hp,hlim⟩ := hq' (k n)
  obtain ⟨q,hq'',hout⟩ := hh n p hp
  obtain ⟨s,hs⟩ := run_good hout
  obtain ⟨N,hN⟩ := finite_stable (P := fun i t => B (k n) t i = p i)
    s (fun i _ => hlim i)
  refine ⟨q 0,hq'',max N s,fun t ht => ?_⟩
  exact congrArg (fun z : Option ℕ => z.getD 0) (hs _ (hN t (by omega)) t (by omega))

theorem no_graph_index : ¬ LimitIndex GIndRed :=
  fun h => no_direct (direct_of_graph h)

theorem index_not_from_graph : ¬ WRed (Named GIndRed) IndRed :=
  fun h => no_graph_index (limit_transfer h selector)

/-- Dagstuhl 25131 §4.5, the second question. The original graph
problem is strictly weaker than the graph-index problem. -/
theorem strict : WRed IndRed (Named GIndRed) ∧ ¬ WRed (Named GIndRed) IndRed :=
  ⟨graph_from_index,index_not_from_graph⟩

#print axioms D25131.limit_transfer
#print axioms D25131.no_graph_index
#print axioms D25131.strict
end
end D25131
