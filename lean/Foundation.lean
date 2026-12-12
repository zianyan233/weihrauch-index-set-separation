import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List

/-!
One fixed acceptable numbering of partial recursive functions. A program
index is a natural number, not an oracle for its own graph. We use the
diagonal halting set. The bounded evaluator is monotone, sound, complete
and undefined beyond its stage. All computability predicates below use
Mathlib's definitions.
-/
namespace D25131
noncomputable section
open Encodable Denumerable Nat.Partrec.Code
open Nat.Partrec (Code)

def φ (c x : ℕ) : Part ℕ := eval (ofNat Code c) x
def U (t c x : ℕ) : Option ℕ := evaln t (ofNat Code c) x
def K (e : ℕ) : Prop := (φ e e).Dom

theorem pU {α : Type} [Primcodable α] {t c x : α → ℕ}
    (ht : Primrec t) (hc : Primrec c) (hx : Primrec x) :
    Primrec fun i => U (t i) (c i) (x i) :=
  primrec_evaln.comp ((ht.pair ((Primrec.ofNat Code).comp hc)).pair hx)

theorem cU {α : Type} [Primcodable α] {t c x : α → ℕ}
    (ht : Computable t) (hc : Computable c) (hx : Computable x) :
    Computable fun i => U (t i) (c i) (x i) :=
  primrec_evaln.to_comp.comp ((ht.pair ((Computable.ofNat Code).comp hc)).pair hx)

theorem rφ {α : Type} [Primcodable α] {c x : α → ℕ}
    (hc : Computable c) (hx : Computable x) : Partrec fun i => φ (c i) (x i) :=
  eval_part.comp ((Computable.ofNat Code).comp hc) hx

theorem compile {α : Type} [Primcodable α] {g : α → ℕ →. ℕ}
    (hg : Partrec₂ g) :
    ∃ c : α → ℕ, Primrec c ∧ Function.Injective c ∧ ∀ a, φ (c a) = g a := by
  obtain ⟨d,hd⟩ := exists_code.mp hg
  let c := fun a : α => encode (curry d (encode a))
  refine ⟨c,Primrec.encode.comp (primrec₂_curry.comp (Primrec.const d) Primrec.encode),?_,?_⟩
  · intro a b h
    exact Encodable.encode_injective (curry_inj (Encodable.encode_injective h)).2
  · intro a
    funext x
    simp [φ,c,hd,Part.map_id']

theorem fixed {g : ℕ → ℕ →. ℕ} (hg : Partrec₂ g) : ∃ n, φ n = g n := by
  obtain ⟨c,hc⟩ := fixed_point₂
    (f := fun c x => g (encode c) x)
    (hg.comp (Computable.encode.comp Computable.fst) Computable.snd).to₂
  exact ⟨encode c, by funext x; simpa [φ] using congrFun hc x⟩

theorem finite_stable {P : ℕ → ℕ → Prop} (b : ℕ)
    (h : ∀ i < b, ∃ N, ∀ t ≥ N, P i t) :
    ∃ N, ∀ t ≥ N, ∀ i < b, P i t := by
  induction b with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨N,hN⟩ := ih fun i hi => h i (by omega)
    obtain ⟨M,hM⟩ := h b (by omega)
    refine ⟨max N M,fun t ht i hi => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h'
    · exact hM t (by omega)
    · exact hN t (by omega) i h'

theorem pBoundAll {α : Type} [Primcodable α] {b : α → ℕ} {P : ℕ → α → Prop}
    (hb : Primrec b) (hp : PrimrecRel P) :
    PrimrecPred fun a => ∀ i < b a, P i a :=
  (hp.forall_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq (by simp)

theorem pBoundEx {α : Type} [Primcodable α] {b : α → ℕ} {P : ℕ → α → Prop}
    (hb : Primrec b) (hp : PrimrecRel P) :
    PrimrecPred fun a => ∃ i < b a, P i a :=
  (hp.exists_mem_list.comp (Primrec.list_range.comp hb) Primrec.id).of_eq (by simp)

theorem seen {t c x y : ℕ} (h : y ∈ U t c x) : y ∈ φ c x := evaln_sound h
theorem later {t s c x y : ℕ} (ht : t ≤ s) (h : y ∈ U t c x) : y ∈ U s c x :=
  evaln_mono ht h
theorem bounded {t c x y : ℕ} (h : y ∈ U t c x) : x < t := evaln_bound h
theorem appears {c x y : ℕ} (h : y ∈ φ c x) : ∃ t, y ∈ U t c x := evaln_complete.mp h

theorem no_value {t c x : ℕ} (h : ¬ (φ c x).Dom) : U t c x = none := by
  cases he : U t c x with
  | none => rfl
  | some y => exact False.elim (h (seen (show y ∈ U t c x from he)).1)

theorem some_value {t c x : ℕ} (h : U t c x ≠ none) : ∃ y, y ∈ U t c x := by
  cases he : U t c x with
  | none => contradiction
  | some y => exact ⟨y,rfl⟩

theorem nonempty {t c x y : ℕ} (h : y ∈ U t c x) : U t c x ≠ none := by
  intro he
  simp [he] at h

/-- One-one reduction from the complement of diagonal halting to the
index set of the partial function at n. -/
def Reduction (n : ℕ) (f : ℕ → ℕ) : Prop :=
  Computable f ∧ Function.Injective f ∧ ∀ e, (φ (f e) = φ n ↔ ¬ K e)

def graph (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  if f p.unpair.1 = p.unpair.2 then 1 else 0

def IndRed (n : ℕ) (p : ℕ → ℕ) : Prop := ∃ f, Reduction n f ∧ p = graph f
def G (p : ℕ → ℕ) (h : ℕ) : Prop := ∀ x, φ h x = Part.some (p x)
def GIndRed (n h : ℕ) : Prop := ∃ p, IndRed n p ∧ G p h
def Direct (n h : ℕ) : Prop := ∃ f, Reduction n f ∧ G f h

def LimitIndex (P : ℕ → ℕ → Prop) : Prop :=
  ∃ A : ℕ → ℕ → ℕ, Computable₂ A ∧ ∀ n, ∃ h, P n h ∧ ∃ T, ∀ t ≥ T, A n t = h

def LimitGraph (P : ℕ → (ℕ → ℕ) → Prop) : Prop :=
  ∃ B : ℕ → ℕ → ℕ → ℕ, (Computable fun a : (ℕ × ℕ) × ℕ => B a.1.1 a.1.2 a.2) ∧
    ∀ n, ∃ p, P n p ∧ ∀ x, ∃ T, ∀ t ≥ T, B n t x = p x

#print axioms D25131.compile
#print axioms D25131.fixed
end
end D25131
