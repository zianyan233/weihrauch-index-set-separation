import Modes

namespace D25131
noncomputable section

abbrev Arg := (ℕ × ℕ) × Bool

/-- At input x an observed halt switches to the empty or constant-zero
partial function. Otherwise the original computation is followed. -/
def switching (a : Arg) (x : ℕ) : Part ℕ :=
  Nat.rfindOpt fun t =>
    if U x a.1.2 a.1.2 = none then U t a.1.1 x
    else if a.2 = true then none else some 0

theorem rSwitch : Partrec₂ switching := by
  unfold Partrec₂ switching
  apply Partrec.rfindOpt
  apply Primrec₂.to_comp
  let W := (Arg × ℕ) × ℕ
  have i : Primrec (fun w : W => w.1.1) := Primrec.fst.comp Primrec.fst
  have x : Primrec (fun w : W => w.1.2) := Primrec.snd.comp Primrec.fst
  have n := Primrec.fst.comp (Primrec.fst.comp i)
  have e := Primrec.snd.comp (Primrec.fst.comp i)
  exact Primrec.ite (Primrec.eq.comp (pU x e e) (Primrec.const none))
    (pU Primrec.snd n x)
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp i) (Primrec.const true))
      (Primrec.const none) (Primrec.const (some 0)))

theorem switch_correct (n e : ℕ) :
    switching ((n,e),mode n e) = φ n ↔ ¬ K e := by
  constructor
  · intro he hk
    by_cases hb : mode n e = true
    · obtain ⟨x,_,hd,hx⟩ := (mode_spec n e).mp hb
      rw [← he] at hd
      obtain ⟨t,y,hy⟩ := Nat.rfindOpt_dom.mp hd
      simp [hx hk,hb] at hy
    · obtain ⟨T,hT⟩ := halt_stable e
      let x := max T e
      have hx := (hT x (le_max_left _ _)).mpr hk
      have hd : (switching ((n,e),mode n e) x).Dom := by
        apply Nat.rfindOpt_dom.mpr
        exact ⟨0,0,by simp [hx,hb]⟩
      rw [he] at hd
      exact hb ((mode_spec n e).mpr ⟨x,le_max_right _ _,hd,fun _ => hx⟩)
  · intro hk
    funext x
    have hx : U x e e = none := no_value hk
    simp only [switching,hx,if_true]
    exact (Nat.Partrec.Code.eval_eq_rfindOpt _ _).symm

theorem graph_prim {f : ℕ → ℕ} (hf : Primrec f) : Primrec (graph f) :=
  Primrec.ite (Primrec.eq.comp (hf.comp (Primrec.fst.comp Primrec.unpair))
    (Primrec.snd.comp Primrec.unpair)) (Primrec.const 1) (Primrec.const 0)

theorem selector : LimitGraph IndRed := by
  obtain ⟨C,hC,hi,hcode⟩ := compile rSwitch
  let f (n e : ℕ) := C ((n,e),mode n e)
  let approx (n t e : ℕ) := C ((n,e),bit n e t)
  have hf (n : ℕ) : Reduction n (f n) := by
    refine ⟨(hC.comp (((Primrec.const n).pair Primrec.id).pair (row n))).to_comp,?_,?_⟩
    · intro i j h
      exact congrArg (fun a : Arg => a.1.2) (hi h)
    · intro e
      rw [show f n e = C ((n,e),mode n e) from rfl,hcode]
      exact switch_correct n e
  refine ⟨fun n t => graph (approx n t),?_,?_⟩
  · apply Primrec.to_comp
    let W := (ℕ × ℕ) × ℕ
    have n : Primrec (fun a : W => a.1.1) := Primrec.fst.comp Primrec.fst
    have t : Primrec (fun a : W => a.1.2) := Primrec.snd.comp Primrec.fst
    have e : Primrec (fun a : W => a.2.unpair.1) :=
      Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
    exact Primrec.ite (Primrec.eq.comp (hC.comp ((n.pair e).pair (pBit n e t)))
      (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))) (Primrec.const 1) (Primrec.const 0)
  · intro n
    refine ⟨graph (f n),⟨f n,hf n,rfl⟩,?_⟩
    intro i
    obtain ⟨T,hT⟩ := bit_limit n i.unpair.1
    exact ⟨T,fun t ht => by simp only [graph,approx,f,hT t ht]⟩

theorem graph_computable {f : ℕ → ℕ} (hf : Computable f) : Computable (graph f) := by
  have h := Primrec.eq.decide.to_comp.comp (hf.comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)
  exact (Computable.cond h (Computable.const 1) (Computable.const 0)).of_eq
    fun x => by simp [graph,Bool.cond_decide]

theorem graph_index {p : ℕ → ℕ} (hp : Computable p) : ∃ h, G p h := by
  obtain ⟨d,hd⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hp.partrec)
  exact ⟨Encodable.encode d,fun x => by simp [φ,hd]⟩

theorem total_R (n : ℕ) : ∃ p, IndRed n p := by
  obtain ⟨_,_,h⟩ := selector
  obtain ⟨p,hp,_⟩ := h n
  exact ⟨p,hp⟩

theorem total_J (n : ℕ) : ∃ h, GIndRed n h := by
  obtain ⟨_,f,hf,rfl⟩ := total_R n
  obtain ⟨h,hh⟩ := graph_index (graph_computable hf.1)
  exact ⟨h,graph f,⟨f,hf,rfl⟩,hh⟩

#print axioms D25131.selector
#print axioms D25131.total_J
end
end D25131
