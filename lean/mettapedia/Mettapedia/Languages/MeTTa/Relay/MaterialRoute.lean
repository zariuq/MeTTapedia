module

public import Mettapedia.Languages.MeTTa.Relay.MaterialFormation
public import Mettapedia.Languages.MeTTa.Relay.IndexExpansion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyRevision

/-!
# A change of measurement at an internal edge

A producer and a consumer each have a numerical program. The
submitted proof connects them at a particular input. Its conclusion
need not expose the quantity passed between them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.MaterialRoute

open Mettapedia.TypeTheory
open Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily Paths IndexedSource Ground
open MaterialSets.Hypersets MaterialFormation

abbrev Method := ProductRecursion.Unary
variable (f g : Method)

def axes : List (Axis 0) := [.number]
def header : Header 0 :=
  ⟨.endAt,Fin.elim0,.more .number (.sort 0)⟩

abbrev num {n : ℕ} : IndexedSource.Term n := .const `Nat
def route {n} (x : IndexedSource.Term n) : IndexedSource.Term n := .app (.const `Route) x
def input (h : Method) : IndexedSource.Term 1 :=
  route (.app (ProductRecursion.functionAt h 1) (.var 0))

def source : InductionArticle.Article :=
  ⟨`Route,0,.pi num (.head 0),[
    ⟨`entry,.pi num (input f),[.data]⟩,
    ⟨`finish,.pi num (.pi (input g) (route (.var 1))),[.data,.child]⟩]⟩

theorem structural : InductionArticle.verify (source f g) = true := by
  have fresh := arithmetic_fresh (key := `Route) (by simp)
  simp [InductionArticle.verify,source,InductionArticle.arity,absent,InductionArticle.checkRow,
      InductionArticle.agrees,fields,scan,terminal,full,uniform,spine,num,input,route,fresh]

def atIndex {n} {Γ : Context 0 n} (i : Index Γ) : Target Γ axes :=
  .next (a := .number) i .done

abbrev one := push header.roles.context .number
abbrev two := push one .other

def test (f : Method) : Target one axes :=
  atIndex (.compute f (.localNat (.localAt 0)))

def declarations : Rows header.roles axes 2
  | ⟨0,_⟩ => .bind (.plain .nat) (.endAt (test f))
  | ⟨1,_⟩ => .bind (.plain .nat) (.bind (.recursive (test g))
     (.endAt (atIndex (Γ := two) (.localNat (.localAt 1)))))

def compiled : Compiled (source f g) where
  inputs := header
  rows := declarations f g
  checked := structural f g
  header := by
    apply written_kind.mpr
    refine ⟨Block.read_iff.mpr ⟨?_,?_⟩,rfl⟩ <;> intro i <;> exact i.elim0
  recovered := by
    intro i
    apply written_roundtrip
    · change Fin 2 at i; fin_cases i <;>
        simp [declarations,test,Row.fresh,Argument.fresh,Domain.raw,absent,source]
    · change Fin 2 at i; fin_cases i <;>
        simp [Permitted,declarations,test,Row.storesCode,Argument.storesCode,Domain.storesCode]
    · change Fin 2 at i; fin_cases i <;> rfl
  positions := by intro i; change Fin 2 at i; fin_cases i <;> rfl

theorem accepted : compile (source f g) = some (compiled f g) := complete (compiled f g)

def replace {n} {Γ : Context 0 n} (f : Method) : Target Γ axes → Target Γ axes
  | .next (.compute _ t) .done => atIndex (.compute f t)
  | other => other

def edit : Edit axes 2 :=
  ⟨fun tag _ _ t => replace (if tag.val = 0 then f else g) t⟩

theorem edited (a b : Method) :
    (edit f g).rows (declarations a b) = declarations f g := by
  funext tag
  fin_cases tag <;> rfl

noncomputable section

def base : Base.{0} 0 := .plain Fin.elim0 Catalogue.finite
def key (n : ℕ) : Indices base axes := ⟨⟨n⟩,.unit⟩

def label (tag : Fin 2) : DeclName := if tag.val = 0 then `entry else `finish

theorem labelled (tag : Fin 2) : (source f g).constructors[tag].label = label tag := by
  fin_cases tag <;> rfl

theorem distinct : Function.Injective label := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [label]

def initial (n : ℕ) : Witness base (declarations f g) (key (ProductRecursion.apply f n)) :=
  .cite (0 : Fin 2) (.number n (.finish (test f)))

def evidence (n : ℕ) : Witness base (declarations f f) (key n) :=
  .cite (1 : Fin 2) (.number n (.child (t := test f) (initial f f n)
     (.finish (atIndex (Γ := two) (.localNat (.localAt 1))))))

def word (n : ℕ) : Raw :=
  let x := ProductRecursion.numeral n
  .app (.app (.const `finish) x) (.app (.const `entry) x)

theorem spelled (n : ℕ) : (evidence f n).term label = word n := by
  simp [evidence,initial,Witness.term,Supply.terms,word,label,applyArgs]

theorem key_eq {n m : ℕ} : key n = key m ↔ n = m :=
  ⟨fun h => congrArg (fun x : Indices base axes => x.1.down) h,by rintro rfl; rfl⟩

variable (a : Method)

theorem fits (n k : ℕ) :
    (evidence a n).boundary.Fits (edit f g) (key k) ↔
      n = k ∧ ProductRecursion.apply f n = ProductRecursion.apply g n := by
  simp only [evidence,initial,Witness.boundary,Supply.boundary,Boundary.Fits,
    Boundary.attach,List.forall_mem_cons,List.append_nil,List.not_mem_nil,false_implies,
    implies_true,and_true]
  change key n = key k ∧ key (ProductRecursion.apply f n) =
    key (ProductRecursion.apply g n) ↔ _
  rw [key_eq,key_eq]

def valid (n k : ℕ) :=
  ∃ v : Witness base (declarations f g) (key k),
    v.term label = word n ∧ v.member ∈ ((compiled f g).model base (key k)).carrier

theorem valid_iff (n k : ℕ) :
    valid f g n k ↔ n = k ∧ ProductRecursion.apply f n = ProductRecursion.apply g n := by
  have law := (evidence f n).material_recheck (edit f g) distinct (key k)
  rw [edited,spelled,fits] at law
  exact law

def preserved (n : ℕ) :=
  ∃ v : Witness base (declarations f g) (key n), v.term label = word n ∧
     v.boundary.intermediates Edit.keep = (evidence a n).boundary.intermediates Edit.keep

theorem preserved_iff (n : ℕ) :
    preserved f g a n ↔
      ProductRecursion.apply f n = ProductRecursion.apply a n ∧
      ProductRecursion.apply g n = ProductRecursion.apply a n := by
  have law := (evidence a n).all_judgments (edit f g) distinct
  rw [edited,spelled] at law
  unfold preserved
  rw [law]
  simp only [evidence,initial,Witness.boundary,Supply.boundary,Boundary.Fixed,
    Boundary.attach,List.forall_mem_cons,List.append_nil,List.not_mem_nil,false_implies,
    implies_true,and_true]
  change key n = key n ∧ key (ProductRecursion.apply f n) =
    key (ProductRecursion.apply a n) ∧ key (ProductRecursion.apply g n) =
    key (ProductRecursion.apply a n) ↔ _
  simp only [key_eq, true_and]

/-- For all inputs, keeping this composite proof at the same root
has exactly the strength of agreement of the two numerical methods. -/
theorem every_input :
    (∀ n, valid f g n n) ↔ ProductRecursion.apply f = ProductRecursion.apply g := by
  simp only [valid_iff,true_and,funext_iff]

theorem compensate (n : ℕ) (different : ProductRecursion.apply f n ≠ ProductRecursion.apply g n) :
    valid f f n n ∧ ¬valid g f n n ∧ ¬valid f g n n ∧ valid g g n n ∧ ¬preserved g g f n := by
  simp [valid_iff,preserved_iff,different,Ne.symm different]

def increase : Method := .succ (.var 0)
def increaseTwo : Method := .succ increase

theorem two_scales (n : ℕ) :
    valid increase increase n n ∧ ¬valid increaseTwo increase n n ∧
    ¬valid increase increaseTwo n n ∧ valid increaseTwo increaseTwo n n ∧ ¬preserved increaseTwo increaseTwo increase n :=
  compensate _ _ _ (by change n+1 ≠ n+1+1; omega)

end

open SignatureFormation (Binding)

def named : InductionArticle.Article :=
  let use (h : DeclName) : IndexedSource.Term 1 := route (.app (.const h) (.var 0))
  ⟨`Route,0,.pi num (.head 0),[
    ⟨`entry,.pi num (use `provide),[.data]⟩,
    ⟨`finish,.pi num (.pi (use `expectIndex) (route (.var 1))),[.data,.child]⟩]⟩

/-- Only four lookups in the expanded signature matter here. -/
theorem interpreted (ds : List Binding)
    (nat : IndexExpansion.compile Tm.const ds `Nat = .const `Nat)
    (self : IndexExpansion.compile Tm.const ds `Route = .const `Route)
    (produces : IndexExpansion.compile Tm.const ds `provide = .lam f.raw)
    (expects : IndexExpansion.compile Tm.const ds `expectIndex = .lam g.raw) :
    IndexExpansion.openArticle named ds = source f g := by
  simp [IndexExpansion.openArticle, IndexExpansion.present, IndexExpansion.entry,
    ConstantExpansion.expand,named,source,num,input,route,nat,self,produces,expects,
    ProductRecursion.functionAt,liftClosed,rename]

end Mettapedia.Languages.MeTTa.Relay.MaterialRoute
