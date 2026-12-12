import MatchingReader

namespace D25131
noncomputable section
open Encodable

lemma force_padding {C : PairMap} (hc : Padding C) {f : Baire}
    (hf : Computable f) : Computable (fun x => C (x,f x)) ∧
      Function.Injective (fun x => C (x,f x)) :=
  ⟨hc.1.to_comp.comp (Computable.id.pair hf),fun _ _ h => congrArg Prod.fst (hc.2.1 h)⟩

/-- For the true but unknown program of the oracle, a match always exists.
Any matching program, even an otherwise incorrect one, suffices. -/
theorem sharp_from_reduction : Blind SharpProd IndRed := by
  obtain ⟨C,hC⟩ := padding_exists
  obtain ⟨Z,hZ,hz⟩ := trigger_exists C hC.1
  refine ⟨matchingReader Z Z C,matching_comp hZ hZ hC.1,fun _ _ _ => rfl,?_⟩
  rintro n _ ⟨g,hg,rfl⟩
  have hm (x : ℕ) : ∃ y, MatchAt Z Z (graph g) x y := by
    obtain ⟨h,hh⟩ := graph_index hg.1
    exact ⟨g (Z (x,h)),h,Part.eq_some_iff.mp (hh _),by simp [graph]⟩
  obtain ⟨f,hf,hmatch,hscan⟩ := matching_row hZ hZ (graph_computable hg.1) hm
  obtain ⟨hcomp,hinj⟩ := force_padding hC hf
  refine ⟨graph (fun x => C (x,f x)),⟨_,hcomp,hinj,?_,rfl⟩,matching_correct n hscan⟩
  intro x
  obtain ⟨h,he,hex⟩ := hmatch x
  have hval : g (Z (x,h)) = f x := by simpa [graph] using hex
  have hk : K (Z (x,h)) ↔ WE x (C (x,f x)) := by
    rw [hz]
    constructor
    · rintro ⟨y,hy,hw⟩
      rwa [← Part.mem_unique hy he]
    · exact fun hw => ⟨_,he,hw⟩
  rw [hC.2.2,← hk,← hg.2.2 (Z (x,h)),hval]

def reversed (a : ℕ × ℕ) := Nat.pair a.2 a.1

theorem prim_reversed : Primrec reversed := Primrec₂.natPair.comp Primrec.snd Primrec.fst

lemma lookup_partial {n h : ℕ} {g : Baire} (hg : LooseProd n g) (hh : G g h) (x y : ℕ) :
    y ∈ lookup h x ↔ g (Nat.pair x y) = 1 := by
  unfold G at hh
  unfold lookup
  refine (Nat.mem_rfind (p := fun z => (φ h (Nat.pair x z)).map fun b => decide (b = 1))
    (n := y)).trans ?_
  constructor
  · rintro ⟨hy,_⟩
    simpa [hh,eq_comm] using hy
  · intro hy
    constructor
    · simp [hh,hy]
    · intro a ha
      have hne : g (Nat.pair x a) ≠ 1 := fun he => (ne_of_lt ha) (hg.2.2.1 _ _ _ he hy)
      simp [hh,hne]

/-- Even when the supplied productive graph omits some rows, the
self-querying program is forced to answer this particular question. -/
theorem reverse_match {n : ℕ} {g : Baire} {E : PairMap} (hg : LooseProd n g)
    (hE : Primrec E) (he : ∀ x h y,
       WE (E (x,h)) y ↔ K x ∧ y ∈ φ h (Nat.pair h x)) :
    ∀ x, ∃ y, MatchAt E reversed g x y := by
  obtain ⟨j,hj⟩ := graph_index hg.1
  have hv : Partrec (fun z : ℕ => lookup j (E (z.unpair.2,z.unpair.1))) :=
    lookup_rec.comp (Computable.const j) (hE.to_comp.comp
      ((Computable.snd.comp Computable.unpair).pair (Computable.fst.comp Computable.unpair)))
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hv)
  let h := encode c
  intro x
  have hy (y : ℕ) : y ∈ φ h (Nat.pair h x) ↔ g (Nat.pair (E (x,h)) y) = 1 := by
    rw [← lookup_partial hg hj]
    simp [φ,h,hc]
  by_cases hd : (φ h (Nat.pair h x)).Dom
  · obtain ⟨y,hm⟩ := Part.dom_iff_mem.mp hd
    exact ⟨y,h,hm,(hy y).mp hm⟩
  · have hzero : ∀ b, WE (E (x,h)) b → φ b = φ n :=
      fun b hb => False.elim (hd ((he _ _ _).mp hb).2.1)
    obtain ⟨b,hb,_⟩ := hg.2.2.2 (E (x,h)) hzero
    exact False.elim (hd ((hy b).mpr hb).1)

theorem reduction_from_loose : Blind IndRed LooseProd := by
  obtain ⟨C,hC⟩ := padding_exists
  obtain ⟨E,hE,he⟩ := singleton_exists
  refine ⟨matchingReader E reversed C,matching_comp hE prim_reversed hC.1,fun _ _ _ => rfl,?_⟩
  intro n g hg
  obtain ⟨f,hf,hmatch,hscan⟩ :=
    matching_row hE prim_reversed hg.1 (reverse_match hg hE he)
  obtain ⟨hcomp,hinj⟩ := force_padding hC hf
  refine ⟨graph (fun x => C (x,f x)),⟨_,⟨hcomp,hinj,?_⟩,rfl⟩,matching_correct n hscan⟩
  intro x
  obtain ⟨h,hy,hg'⟩ := hmatch x
  have small (b : ℕ) (hb : WE (E (x,h)) b) : b = f x :=
    Part.mem_unique ((he _ _ _).mp hb).2 hy
  have esc (hs : ∀ b, WE (E (x,h)) b → φ b = φ n) :
      φ (f x) = φ n ∧ ¬ WE (E (x,h)) (f x) := by
    obtain ⟨b,hb,h1,h2⟩ := hg.2.2.2 _ hs
    rw [hg.2.2.1 _ _ _ hg' hb]
    exact ⟨h1,h2⟩
  rw [hC.2.2]
  constructor
  · intro hx hk
    exact (esc (fun b hb => by rw [small b hb,hx])).2 ((he _ _ _).mpr ⟨hk,hy⟩)
  · intro hk
    exact (esc fun b hb => False.elim (hk ((he _ _ _).mp hb).1)).1

/-- The first question of §4.5. Both postprocessors ignore the original
integer.  This is stronger than ordinary Weihrauch equivalence. -/
theorem productive_blind : Blind IndProd IndRed ∧ Blind IndRed IndProd :=
  ⟨sharp_from_reduction.strengthen sharp_prod (fun _ _ h => h),
   reduction_from_loose.strengthen (fun _ _ h => h) prod_loose⟩

theorem productive_equivalence : WRed IndProd IndRed ∧ WRed IndRed IndProd :=
  ⟨productive_blind.1.ordinary,productive_blind.2.ordinary⟩

theorem total_IndProd (n : ℕ) : ∃ g, IndProd n g := by
  obtain ⟨p,hp⟩ := total_R n
  obtain ⟨_,_,_,h⟩ := productive_blind.1
  obtain ⟨q,hq,_⟩ := h n p hp
  exact ⟨q,hq⟩

#print axioms D25131.sharp_from_reduction
#print axioms D25131.reverse_match
#print axioms D25131.reduction_from_loose
#print axioms D25131.productive_blind
#print axioms D25131.productive_equivalence
#print axioms D25131.total_IndProd
end
end D25131
