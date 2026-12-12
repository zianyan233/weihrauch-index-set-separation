import Selector

/-!
Discrete inputs; outputs are Baire names. A total computable finite-stage
reader is a Type-2 procedure: a successful prefix supplies one output
digit, and every requested digit must be supplied. Consistency is only
required along valid oracle answers. Conversely a usual oracle-machine
postprocessor can use a prefix of length t for t steps, suspending with
none on an out-of-prefix query. Integer names are read at coordinate 0.
-/
namespace D25131
noncomputable section

abbrev Baire := ℕ → ℕ
abbrev Problem := ℕ → Baire → Prop
abbrev Reader := ℕ → ℕ → List ℕ → Option ℕ

def pref (p : Baire) (t : ℕ) : List ℕ := (List.range t).map p

def ReaderComp (r : Reader) : Prop :=
  Computable fun a : (ℕ × ℕ) × List ℕ => r a.1.1 a.1.2 a.2

def Produces (r : Reader) (n : ℕ) (p q : Baire) : Prop :=
  (∀ i, ∃ t, r n i (pref p t) = some (q i)) ∧
  (∀ i t y, r n i (pref p t) = some y → y = q i)

/-- Ordinary Weihrauch reduction for total problems with integer inputs.
The postprocessor retains the original input. -/
def WRed (P Q : Problem) : Prop :=
  ∃ k : ℕ → ℕ, Computable k ∧ ∃ r : Reader, ReaderComp r ∧
    ∀ n p, Q (k n) p → ∃ q, P n q ∧ Produces r n p q

def Named (P : ℕ → ℕ → Prop) : Problem := fun n p => P n (p 0)

def execute (_ i : ℕ) (l : List ℕ) : Option ℕ :=
  U l.length ((l[0]?).getD 0) i

theorem execute_comp : ReaderComp execute :=
  cU (Computable.list_length.comp Computable.snd)
    (Computable.option_getD (Computable.list_getElem?.comp Computable.snd (Computable.const 0))
      (Computable.const 0)) (Computable.snd.comp Computable.fst)

theorem execute_eq (n i : ℕ) (p : Baire) (t : ℕ) :
    execute n i (pref p t) = U t (p 0) i := by
  by_cases ht : 0 < t
  · simp [execute,pref,List.getElem?_range ht]
  · have he (c : ℕ) : U t c i = none := by
      by_contra hh
      obtain ⟨_,hy⟩ := some_value hh
      exact ht (lt_of_le_of_lt (Nat.zero_le _) (bounded hy))
    simp [execute,pref,he]

theorem graph_from_index : WRed IndRed (Named GIndRed) := by
  refine ⟨id,Computable.id,execute,execute_comp,?_⟩
  intro n p h
  obtain ⟨q,hq,hg⟩ := h
  refine ⟨q,hq,?_,?_⟩
  · intro i
    obtain ⟨t,ht⟩ := appears (Part.eq_some_iff.mp (hg i))
    exact ⟨t,by rw [execute_eq]; exact ht⟩
  · intro i t y he
    rw [execute_eq] at he
    exact Part.mem_unique (seen (show y ∈ U t (p 0) i from he)) (Part.eq_some_iff.mp (hg i))

/-- A label index for a total characteristic graph compiles to a
function program by searching for the unique '1' on each row. This is
a syntactic operation on *all* integers, including incorrect guesses. -/
def lookup (h x : ℕ) : Part ℕ :=
  Nat.rfind fun y => (φ h (Nat.pair x y)).map fun b => decide (b = 1)

theorem lookup_rec : Partrec₂ lookup := by
  unfold Partrec₂ lookup
  apply Partrec.rfind
  have h : Computable (fun a : (ℕ × ℕ) × ℕ => a.1.1) := Computable.fst.comp Computable.fst
  have k := Primrec₂.natPair.to_comp.comp
    (Computable.snd.comp (Computable.fst (α := ℕ × ℕ) (β := ℕ))) Computable.snd
  exact (rφ h k).map ((Primrec.eq.decide.comp Primrec.snd (Primrec.const 1)).to₂.to_comp)

theorem lookup_correct {f : ℕ → ℕ} {h : ℕ} (hg : G (graph f) h) (x : ℕ) :
    lookup h x = Part.some (f x) := by
  unfold G at hg
  apply Part.eq_some_iff.mpr
  apply (Nat.mem_rfind (p := fun y => (φ h (Nat.pair x y)).map fun b => decide (b = 1))
    (n := f x)).mpr
  constructor
  · simp [hg,graph]
  · intro m hm
    simp [hg,graph,ne_of_gt hm]

theorem direct_of_graph : LimitIndex GIndRed → LimitIndex Direct := by
  rintro ⟨A,ha,hlim⟩
  obtain ⟨C,hC,_,hc⟩ := compile lookup_rec
  refine ⟨fun n t => C (A n t), hC.to_comp.comp₂ ha,?_⟩
  intro n
  obtain ⟨h,⟨p,⟨f,hf,rfl⟩,hg⟩,T,hT⟩ := hlim n
  exact ⟨C h,⟨f,hf,fun x => by rw [hc]; exact lookup_correct hg x⟩,
    T,fun t ht => congrArg C (hT t ht)⟩

#print axioms D25131.graph_from_index
#print axioms D25131.direct_of_graph
end
end D25131
