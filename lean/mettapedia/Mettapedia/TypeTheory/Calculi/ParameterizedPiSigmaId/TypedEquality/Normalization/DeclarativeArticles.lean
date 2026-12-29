module

public import Mettapedia.Logic.DerivationGraph
public import Mettapedia.Logic.TierZero.LeastProofSlice
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenComparison
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenSchemaMatching

/-!
# Finite articles for dependent judgments with written domains

An article supplies the rule, the instantiating syntax and a list
of earlier premises. Its rule shapes carry no semantic premises.
The same article can be presented to different signatures. Only
declaration lookup, universe policy and individual root equations
need an answer from the receiving signature. Conversion search is
absent from the checker, including for cumulative subtyping and eta.

The independent judgments are Derivable and ATyped. The outer
questions also require formation of the written telescope and type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.DeclarativeArticles

open Mettapedia.Logic
open ExecutableWrittenChecking (SourceContext Agreement)

variable {Head : Type} {n : ℕ}

deriving instance DecidableEq for Statement, SourceContext

inductive Question (Head : Type) where
  | core (s : Statement Head)
  | written {n : ℕ} (Γ : Ctx Head n) (x : ATm Head n) (A : Tm Head n)
  | context {n : ℕ} (Γ : SourceContext Head n)
  | has {n : ℕ} (Γ : SourceContext Head n) (x A : ATm Head n)
  | equal {n : ℕ} (Γ : SourceContext Head n) (x y A : ATm Head n)
  deriving DecidableEq

def Meaning (R : Rules Head) : Question Head → Prop
  | .core s => Derivable R s
  | .written Γ x A => ATyped R Γ x A
  | .context Γ => Γ.Formed R
  | .has Γ x A => Γ.Formed R ∧ (∃ u, R.isUniverse u ∧ ATyped R Γ.erase A (.head u)) ∧
      ATyped R Γ.erase x A.erase
  | .equal Γ x y A => Agreement R Γ x y A

inductive Requirement (Head : Type) where
  | headTyping (h u : Head)
  | isUniverse (u : Head)
  | headEq (h k : Head)
  | join (u v w : Head)
  | cumulative (u v : Head)
  | lookup (k : DeclName) (A : Tm Head 0)
  | root {n : ℕ} (x y : Tm Head n)

def Holds (R : Rules Head) : Requirement Head → Prop
  | .headTyping h u => R.headTyping h u
  | .isUniverse u => R.isUniverse u
  | .headEq h k => R.headEq h k
  | .join u v w => R.join u v w
  | .cumulative u v => R.cumulative u v
  | .lookup k A => R.constantType k = some A
  | .root x y => R.computation.step x y

/-- Each constructor fixes the signature tests, the ordered premises
and the conclusion of a single rule. They are all syntax. -/
inductive Rule (Head : Type) : List (Requirement Head) → List (Question Head) → Question Head → Type where
  | headType {n : Nat} {Γ : Ctx Head n} {h u : Head} :
      Rule Head [.headTyping h u] [] (.core (.typing Γ (.head h) (.head u)))
  | var {n : Nat} {Γ : Ctx Head n} (i : Fin n) :
      Rule Head [] [] (.core (.typing Γ (.var i) (Ctx.lookup Γ i)))
  | const {n : Nat} {Γ : Ctx Head n} {name : DeclName} {type : Tm Head 0} {u : Head} :
      Rule Head [.lookup name type, .isUniverse u] [.core (.typing .nil type (.head u))]
        (.core (.typing Γ (.const name) (liftClosed type)))
  | piForm {n : Nat} {Γ : Ctx Head n} {A : Tm Head n} {B : Tm Head (n + 1)} {u v w : Head} :
      Rule Head [.isUniverse u, .isUniverse v, .join u v w]
        [.core (.typing Γ A (.head u)), .core (.typing (.snoc Γ A) B (.head v))]
        (.core (.typing Γ (.pi A B) (.head w)))
  | sigmaForm {n : Nat} {Γ : Ctx Head n} {A : Tm Head n} {B : Tm Head (n + 1)} {u v w : Head} :
      Rule Head [.isUniverse u, .isUniverse v, .join u v w]
        [.core (.typing Γ A (.head u)), .core (.typing (.snoc Γ A) B (.head v))]
        (.core (.typing Γ (.sigma A B) (.head w)))
  | lamIntro {n : Nat} {Γ : Ctx Head n} {A : Tm Head n} {body B : Tm Head (n + 1)} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ (.pi A B) (.head u)), .core (.typing (.snoc Γ A) body B)]
        (.core (.typing Γ (.lam body) (.pi A B)))
  | appElim {n : Nat} {Γ : Ctx Head n} {g a A : Tm Head n} {B : Tm Head (n + 1)} :
      Rule Head [] [.core (.typing Γ g (.pi A B)), .core (.typing Γ a A)]
        (.core (.typing Γ (.app g a) (inst0 a B)))
  | pairIntro {n : Nat} {Γ : Ctx Head n} {a b A : Tm Head n} {B : Tm Head (n + 1)} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ (.sigma A B) (.head u)),
         .core (.typing Γ a A),
         .core (.typing Γ b (inst0 a B))]
        (.core (.typing Γ (.pair a b) (.sigma A B)))
  | fstElim {n : Nat} {Γ : Ctx Head n} {p A : Tm Head n} {B : Tm Head (n + 1)} :
      Rule Head [] [.core (.typing Γ p (.sigma A B))] (.core (.typing Γ (.fst p) A))
  | sndElim {n : Nat} {Γ : Ctx Head n} {p A : Tm Head n} {B : Tm Head (n + 1)} :
      Rule Head [] [.core (.typing Γ p (.sigma A B))]
        (.core (.typing Γ (.snd p) (inst0 (.fst p) B)))
  | idForm {n : Nat} {Γ : Ctx Head n} {A a b : Tm Head n} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ A (.head u)), .core (.typing Γ a A), .core (.typing Γ b A)]
        (.core (.typing Γ (.id A a b) (.head u)))
  | reflIntro {n : Nat} {Γ : Ctx Head n} {a A : Tm Head n} :
      Rule Head [] [.core (.typing Γ a A)] (.core (.typing Γ (.refl a) (.id A a a)))
  | sub {n : Nat} {Γ : Ctx Head n} {t A B : Tm Head n} :
      Rule Head [] [.core (.typing Γ t A), .core (.sub Γ A B)] (.core (.typing Γ t B))
  | conv {n : Nat} {Γ : Ctx Head n} {t A B : Tm Head n} {u : Head} :
      Rule Head [.isUniverse u] [.core (.typing Γ t A), .core (.equality Γ A B (.head u))]
        (.core (.typing Γ t B))
  | refl {n : Nat} {Γ : Ctx Head n} {a A : Tm Head n} :
      Rule Head [] [.core (.typing Γ a A)] (.core (.equality Γ a a A))
  | symm {n : Nat} {Γ : Ctx Head n} {a b A : Tm Head n} :
      Rule Head [] [.core (.equality Γ a b A)] (.core (.equality Γ b a A))
  | trans {n : Nat} {Γ : Ctx Head n} {a b c A : Tm Head n} :
      Rule Head [] [.core (.equality Γ a b A), .core (.equality Γ b c A)]
        (.core (.equality Γ a c A))
  | convEq {n : Nat} {Γ : Ctx Head n} {a b A B : Tm Head n} {u : Head} :
      Rule Head [.isUniverse u] [.core (.equality Γ a b A), .core (.equality Γ A B (.head u))]
        (.core (.equality Γ a b B))
  | subEq {n : Nat} {Γ : Ctx Head n} {a b A B : Tm Head n} :
      Rule Head [] [.core (.equality Γ a b A), .core (.sub Γ A B)] (.core (.equality Γ a b B))
  | headEq {n : Nat} {Γ : Ctx Head n} {h h' : Head} {A : Tm Head n} :
      Rule Head [.headEq h h'] [.core (.typing Γ (.head h) A), .core (.typing Γ (.head h') A)]
        (.core (.equality Γ (.head h) (.head h') A))
  | piCong {n : Nat} {Γ : Ctx Head n} {A A' : Tm Head n} {B B' : Tm Head (n + 1)} {u v w : Head} :
      Rule Head [.isUniverse u, .isUniverse v, .join u v w]
        [.core (.equality Γ A A' (.head u)), .core (.equality (.snoc Γ A) B B' (.head v))]
        (.core (.equality Γ (.pi A B) (.pi A' B') (.head w)))
  | sigmaCong {n : Nat} {Γ : Ctx Head n} {A A' : Tm Head n}
      {B B' : Tm Head (n + 1)} {u v w : Head} :
      Rule Head [.isUniverse u, .isUniverse v, .join u v w]
        [.core (.equality Γ A A' (.head u)), .core (.equality (.snoc Γ A) B B' (.head v))]
        (.core (.equality Γ (.sigma A B) (.sigma A' B') (.head w)))
  | idCong {n : Nat} {Γ : Ctx Head n} {A A' a a' b b' : Tm Head n} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.equality Γ A A' (.head u)),
         .core (.equality Γ a a' A),
         .core (.equality Γ b b' A)]
        (.core (.equality Γ (.id A a b) (.id A' a' b') (.head u)))
  | lamCong {n : Nat} {Γ : Ctx Head n} {A : Tm Head n} {body body' B : Tm Head (n + 1)} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ (.pi A B) (.head u)), .core (.equality (.snoc Γ A) body body' B)]
        (.core (.equality Γ (.lam body) (.lam body') (.pi A B)))
  | appCong {n : Nat} {Γ : Ctx Head n} {f g a b A : Tm Head n} {B : Tm Head (n + 1)} :
      Rule Head [] [.core (.equality Γ f g (.pi A B)), .core (.equality Γ a b A)]
        (.core (.equality Γ (.app f a) (.app g b) (inst0 a B)))
  | pairCong {n : Nat} {Γ : Ctx Head n} {a a' b b' A : Tm Head n} {B : Tm Head (n + 1)} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ (.sigma A B) (.head u)),
         .core (.equality Γ a a' A),
         .core (.equality Γ b b' (inst0 a B))]
        (.core (.equality Γ (.pair a b) (.pair a' b') (.sigma A B)))
  | fstCong {n : Nat} {Γ : Ctx Head n} {p q A : Tm Head n} {B : Tm Head (n + 1)} :
      Rule Head [] [.core (.equality Γ p q (.sigma A B))]
        (.core (.equality Γ (.fst p) (.fst q) A))
  | sndCong {n : Nat} {Γ : Ctx Head n} {p q A : Tm Head n} {B : Tm Head (n + 1)} :
      Rule Head [] [.core (.equality Γ p q (.sigma A B))]
        (.core (.equality Γ (.snd p) (.snd q) (inst0 (.fst p) B)))
  | reflCong {n : Nat} {Γ : Ctx Head n} {a b A : Tm Head n} :
      Rule Head [] [.core (.equality Γ a b A)]
        (.core (.equality Γ (.refl a) (.refl b) (.id A a a)))
  | betaPi {n : Nat} {Γ : Ctx Head n} {A a : Tm Head n} {body B : Tm Head (n + 1)} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ (.pi A B) (.head u)),
         .core (.typing (.snoc Γ A) body B),
         .core (.typing Γ a A)]
        (.core (.equality Γ (.app (.lam body) a) (inst0 a body) (inst0 a B)))
  | betaFst {n : Nat} {Γ : Ctx Head n} {A a b : Tm Head n} {B : Tm Head (n + 1)} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ (.sigma A B) (.head u)),
         .core (.typing Γ a A),
         .core (.typing Γ b (inst0 a B))]
        (.core (.equality Γ (.fst (.pair a b)) a A))
  | betaSnd {n : Nat} {Γ : Ctx Head n} {A a b : Tm Head n} {B : Tm Head (n + 1)} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ (.sigma A B) (.head u)),
         .core (.typing Γ a A),
         .core (.typing Γ b (inst0 a B))]
        (.core (.equality Γ (.snd (.pair a b)) b (inst0 a B)))
  | root {n : Nat} {Γ : Ctx Head n} {left right A : Tm Head n} :
      Rule Head [.root left right] [.core (.typing Γ left A), .core (.typing Γ right A)]
        (.core (.equality Γ left right A))
  | etaPi {n : Nat} {Γ : Ctx Head n} {f g A : Tm Head n} {B : Tm Head (n + 1)} :
      Rule Head []
        [.core (.typing Γ f (.pi A B)),
         .core (.typing Γ g (.pi A B)),
         .core (.equality (.snoc Γ A) (.app (rename wk f) (.var 0)) (.app (rename wk g) (.var 0)) B)]
        (.core (.equality Γ f g (.pi A B)))
  | etaSigma {n : Nat} {Γ : Ctx Head n} {p q A : Tm Head n} {B : Tm Head (n + 1)} :
      Rule Head []
        [.core (.typing Γ p (.sigma A B)),
         .core (.typing Γ q (.sigma A B)),
         .core (.equality Γ (.fst p) (.fst q) A),
         .core (.equality Γ (.snd p) (.snd q) (inst0 (.fst p) B))]
        (.core (.equality Γ p q (.sigma A B)))
  | subEqual {n : Nat} {Γ : Ctx Head n} {A B : Tm Head n} {u : Head} :
      Rule Head [.isUniverse u] [.core (.equality Γ A B (.head u))] (.core (.sub Γ A B))
  | subUniv {n : Nat} {Γ : Ctx Head n} {u v : Head} :
      Rule Head [.cumulative u v] [] (.core (.sub Γ (.head u) (.head v)))
  | subPi {n : Nat} {Γ : Ctx Head n} {A A' : Tm Head n} {B B' : Tm Head (n + 1)} {u u' w : Head} :
      Rule Head [.isUniverse u, .isUniverse u', .isUniverse w]
        [.core (.typing Γ (.pi A B) (.head u)),
         .core (.typing Γ (.pi A' B') (.head u')),
         .core (.equality Γ A A' (.head w)),
         .core (.sub (.snoc Γ A) B B')]
        (.core (.sub Γ (.pi A B) (.pi A' B')))
  | subSigma {n : Nat} {Γ : Ctx Head n} {A A' : Tm Head n} {B B' : Tm Head (n + 1)} {u u' : Head} :
      Rule Head [.isUniverse u, .isUniverse u']
        [.core (.typing Γ (.sigma A B) (.head u)),
         .core (.typing Γ (.sigma A' B') (.head u')),
         .core (.sub Γ A A'),
         .core (.sub (.snoc Γ A) B B')]
        (.core (.sub Γ (.sigma A B) (.sigma A' B')))
  | subTrans {n : Nat} {Γ : Ctx Head n} {A B C : Tm Head n} :
      Rule Head [] [.core (.sub Γ A B), .core (.sub Γ B C)] (.core (.sub Γ A C))
  | writtenHeadType {n : Nat} {Γ : Ctx Head n} {h u : Head} :
      Rule Head [.headTyping h u] [] (.written Γ (.head h) (.head u))
  | writtenVar {n : Nat} {Γ : Ctx Head n} (i : Fin n) :
      Rule Head [] [] (.written Γ (.var i) (Ctx.lookup Γ i))
  | writtenConst {n : Nat} {Γ : Ctx Head n} {name : DeclName} {type : Tm Head 0} {u : Head} :
      Rule Head [.lookup name type, .isUniverse u] [.core (.typing .nil type (.head u))]
        (.written Γ (.const name) (liftClosed type))
  | writtenPiForm {n : Nat} {Γ : Ctx Head n} {A : ATm Head n}
      {B : ATm Head (n + 1)} {u v w : Head} :
      Rule Head [.isUniverse u, .isUniverse v, .join u v w]
        [.written Γ A (.head u), .written (.snoc Γ A.erase) B (.head v)]
        (.written Γ (.pi A B) (.head w))
  | writtenSigmaForm {n : Nat} {Γ : Ctx Head n} {A : ATm Head n}
      {B : ATm Head (n + 1)} {u v w : Head} :
      Rule Head [.isUniverse u, .isUniverse v, .join u v w]
        [.written Γ A (.head u), .written (.snoc Γ A.erase) B (.head v)]
        (.written Γ (.sigma A B) (.head w))
  | writtenLamBare {n : Nat} {Γ : Ctx Head n} {A : Tm Head n}
      {body : ATm Head (n + 1)} {B : Tm Head (n + 1)} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ (.pi A B) (.head u)), .written (.snoc Γ A) body B]
        (.written Γ (.lamBare body) (.pi A B))
  | writtenLamTyped {n : Nat} {Γ : Ctx Head n} {W : ATm Head n} {A : Tm Head n}
      {body : ATm Head (n + 1)} {B : Tm Head (n + 1)} {u v : Head} :
      Rule Head [.isUniverse v, .isUniverse u]
        [.written Γ W (.head v),
         .core (.equality Γ W.erase A (.head v)),
         .core (.typing Γ (.pi A B) (.head u)),
         .written (.snoc Γ A) body B]
        (.written Γ (.lamTyped W body) (.pi A B))
  | writtenAppElim {n : Nat} {Γ : Ctx Head n} {g a : ATm Head n} {A : Tm Head n}
      {B : Tm Head (n + 1)} :
      Rule Head [] [.written Γ g (.pi A B), .written Γ a A]
        (.written Γ (.app g a) (inst0 a.erase B))
  | writtenPairIntro {n : Nat} {Γ : Ctx Head n} {a b : ATm Head n} {A : Tm Head n}
      {B : Tm Head (n + 1)} {u : Head} :
      Rule Head [.isUniverse u]
        [.core (.typing Γ (.sigma A B) (.head u)),
         .written Γ a A,
         .written Γ b (inst0 a.erase B)]
        (.written Γ (.pair a b) (.sigma A B))
  | writtenFstElim {n : Nat} {Γ : Ctx Head n} {p : ATm Head n} {A : Tm Head n}
      {B : Tm Head (n + 1)} :
      Rule Head [] [.written Γ p (.sigma A B)] (.written Γ (.fst p) A)
  | writtenSndElim {n : Nat} {Γ : Ctx Head n} {p : ATm Head n} {A : Tm Head n}
      {B : Tm Head (n + 1)} :
      Rule Head [] [.written Γ p (.sigma A B)] (.written Γ (.snd p) (inst0 (.fst p.erase) B))
  | writtenIdForm {n : Nat} {Γ : Ctx Head n} {A a b : ATm Head n} {u : Head} :
      Rule Head [.isUniverse u]
        [.written Γ A (.head u), .written Γ a A.erase, .written Γ b A.erase]
        (.written Γ (.id A a b) (.head u))
  | writtenReflIntro {n : Nat} {Γ : Ctx Head n} {a : ATm Head n} {A : Tm Head n} :
      Rule Head [] [.written Γ a A] (.written Γ (.refl a) (.id A a.erase a.erase))
  | writtenConv {n : Nat} {Γ : Ctx Head n} {t : ATm Head n} {A B : Tm Head n} {u : Head} :
      Rule Head [.isUniverse u] [.written Γ t A, .core (.equality Γ A B (.head u))]
        (.written Γ t B)
  | writtenSub {n : Nat} {Γ : Ctx Head n} {t : ATm Head n} {A B : Tm Head n} :
      Rule Head [] [.written Γ t A, .core (.sub Γ A B)] (.written Γ t B)
  | empty : Rule Head [] [] (.context .nil)
  | extend {n : ℕ} {Γ : SourceContext Head n} {A : ATm Head n} {u : Head} :
      Rule Head [.isUniverse u] [.context Γ, .written Γ.erase A (.head u)] (.context (.snoc Γ A))
  | judge {n : ℕ} {Γ : SourceContext Head n} {x A : ATm Head n} {u : Head} :
      Rule Head [.isUniverse u] [.context Γ, .written Γ.erase A (.head u), .written Γ.erase x A.erase]
        (.has Γ x A)
  | compare {n : ℕ} {Γ : SourceContext Head n} {x y A : ATm Head n} :
      Rule Head [] [.has Γ x A, .written Γ.erase y A.erase,
        .core (.equality Γ.erase x.erase y.erase A.erase)] (.equal Γ x y A)

variable {R : Rules Head} {tests : List (Requirement Head)} {ps : List (Question Head)}
    {q : Question Head}

/-- The logic has an instance of a rule exactly at its own ordered
list of premises and a signature satisfying the primitive tests. -/
def rules (R : Rules Head) (ps : List (Question Head)) (q : Question Head) : Prop :=
  ∃ tests, Nonempty (Rule Head tests ps q) ∧ ∀ t ∈ tests, Holds R t

theorem rule_sound (r : Rule Head tests ps q)
    (ok : ∀ t ∈ tests, Holds R t) (below : ∀ a ∈ ps, Meaning R a) : Meaning R q := by
  cases r <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true, Meaning, Holds] at ok below ⊢
  case headType => exact Derivable.headType ok
  case var => exact Derivable.var _
  case const => exact Derivable.const ok.1 below ok.2
  case piForm => exact Derivable.piForm below.1 ok.1 below.2 ok.2.1 ok.2.2
  case sigmaForm => exact Derivable.sigmaForm below.1 ok.1 below.2 ok.2.1 ok.2.2
  case lamIntro => exact Derivable.lamIntro below.1 ok below.2
  case appElim => exact Derivable.appElim below.1 below.2
  case pairIntro => exact Derivable.pairIntro below.1 ok below.2.1 below.2.2
  case fstElim => exact Derivable.fstElim below
  case sndElim => exact Derivable.sndElim below
  case idForm => exact Derivable.idForm below.1 ok below.2.1 below.2.2
  case reflIntro => exact Derivable.reflIntro below
  case sub => exact Derivable.sub below.1 below.2
  case conv => exact Derivable.conv below.1 below.2 ok
  case refl => exact Derivable.refl below
  case symm => exact Derivable.symm below
  case trans => exact Derivable.trans below.1 below.2
  case convEq => exact Derivable.convEq below.1 below.2 ok
  case subEq => exact Derivable.subEq below.1 below.2
  case headEq => exact Derivable.headEq ok below.1 below.2
  case piCong => exact Derivable.piCong below.1 ok.1 below.2 ok.2.1 ok.2.2
  case sigmaCong => exact Derivable.sigmaCong below.1 ok.1 below.2 ok.2.1 ok.2.2
  case idCong => exact Derivable.idCong below.1 ok below.2.1 below.2.2
  case lamCong => exact Derivable.lamCong below.1 ok below.2
  case appCong => exact Derivable.appCong below.1 below.2
  case pairCong => exact Derivable.pairCong below.1 ok below.2.1 below.2.2
  case fstCong => exact Derivable.fstCong below
  case sndCong => exact Derivable.sndCong below
  case reflCong => exact Derivable.reflCong below
  case betaPi => exact Derivable.betaPi below.1 ok below.2.1 below.2.2
  case betaFst => exact Derivable.betaFst below.1 ok below.2.1 below.2.2
  case betaSnd => exact Derivable.betaSnd below.1 ok below.2.1 below.2.2
  case root => exact Derivable.root ok below.1 below.2
  case etaPi => exact Derivable.etaPi below.1 below.2.1 below.2.2
  case etaSigma => exact Derivable.etaSigma below.1 below.2.1 below.2.2.1 below.2.2.2
  case subEqual => exact Derivable.subEqual below ok
  case subUniv => exact Derivable.subUniv ok
  case subPi => exact Derivable.subPi below.1 ok.1 below.2.1 ok.2.1 below.2.2.1 ok.2.2 below.2.2.2
  case subSigma => exact Derivable.subSigma below.1 ok.1 below.2.1 ok.2 below.2.2.1 below.2.2.2
  case subTrans => exact Derivable.subTrans below.1 below.2
  case writtenHeadType => exact ATyped.headType ok
  case writtenVar => exact ATyped.var _
  case writtenConst => exact ATyped.const ok.1 below ok.2
  case writtenPiForm => exact ATyped.piForm below.1 ok.1 below.2 ok.2.1 ok.2.2
  case writtenSigmaForm => exact ATyped.sigmaForm below.1 ok.1 below.2 ok.2.1 ok.2.2
  case writtenLamBare => exact ATyped.lamBare below.1 ok below.2
  case writtenLamTyped => exact ATyped.lamTyped below.1 ok.1 below.2.1 below.2.2.1 ok.2 below.2.2.2
  case writtenAppElim => exact ATyped.appElim below.1 below.2
  case writtenPairIntro => exact ATyped.pairIntro below.1 ok below.2.1 below.2.2
  case writtenFstElim => exact ATyped.fstElim below
  case writtenSndElim => exact ATyped.sndElim below
  case writtenIdForm => exact ATyped.idForm below.1 ok below.2.1 below.2.2
  case writtenReflIntro => exact ATyped.reflIntro below
  case writtenConv => exact ATyped.conv below.1 below.2 ok
  case writtenSub => exact ATyped.sub below.1 below.2
  case empty => exact .nil
  case extend => exact .snoc below.1 below.2 ok
  case judge => exact ⟨below.1, ⟨_,ok,below.2.1⟩, below.2.2⟩
  case compare => exact ⟨below.1.1,below.1.2.1,below.1.2.2,below.2.1,below.2.2⟩

theorem sound (d : Derives (rules R) q) : Meaning R q := by
  induction d with
  | node _ _ step _ ih =>
    obtain ⟨_,⟨code⟩,ok⟩ := step
    exact rule_sound code ok ih

private theorem push (r : Rule Head tests ps q) (ok : ∀ t ∈ tests, Holds R t)
    (below : ∀ a ∈ ps, Derives (rules R) a) : Derives (rules R) q :=
  .node ps q ⟨tests,⟨r⟩,ok⟩ below

private theorem empty {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  List.forall_mem_nil P

private theorem one {α : Type} {P : α → Prop} {x : α} (a : P x) : ∀ y ∈ [x], P y :=
  List.forall_mem_cons.mpr ⟨a,empty⟩

private theorem more {α : Type} {P : α → Prop} {x : α} {xs : List α}
    (a : P x) (as : ∀ y ∈ xs, P y) : ∀ y ∈ x::xs, P y :=
  List.forall_mem_cons.mpr ⟨a,as⟩

theorem core {s : Statement Head} (d : Derivable R s) :
    Derives (rules R) (.core s) := by
  induction d with
  | @headType n Γ h u h1 =>
    exact push (@Rule.headType Head n Γ h u) (one h1) empty
  | @var n Γ i =>
    exact push (@Rule.var Head n Γ i) empty empty
  | @const n Γ name type u h1 _ h2 d1 =>
    exact push (@Rule.const Head n Γ name type u) (more h1 (one h2)) (one d1)
  | @piForm n Γ A B u v w _ h1 _ h2 h3 d1 d2 =>
    exact push (@Rule.piForm Head n Γ A B u v w) (more h1 (more h2 (one h3))) (more d1 (one d2))
  | @sigmaForm n Γ A B u v w _ h1 _ h2 h3 d1 d2 =>
    exact push (@Rule.sigmaForm Head n Γ A B u v w) (more h1 (more h2 (one h3))) (more d1 (one d2))
  | @lamIntro n Γ A body B u _ h1 _ d1 d2 =>
    exact push (@Rule.lamIntro Head n Γ A body B u) (one h1) (more d1 (one d2))
  | @appElim n Γ g a A B _ _ d1 d2 =>
    exact push (@Rule.appElim Head n Γ g a A B) empty (more d1 (one d2))
  | @pairIntro n Γ a b A B u _ h1 _ _ d1 d2 d3 =>
    exact push (@Rule.pairIntro Head n Γ a b A B u) (one h1) (more d1 (more d2 (one d3)))
  | @fstElim n Γ p A B _ d1 =>
    exact push (@Rule.fstElim Head n Γ p A B) empty (one d1)
  | @sndElim n Γ p A B _ d1 =>
    exact push (@Rule.sndElim Head n Γ p A B) empty (one d1)
  | @idForm n Γ A a b u _ h1 _ _ d1 d2 d3 =>
    exact push (@Rule.idForm Head n Γ A a b u) (one h1) (more d1 (more d2 (one d3)))
  | @reflIntro n Γ a A _ d1 =>
    exact push (@Rule.reflIntro Head n Γ a A) empty (one d1)
  | @sub n Γ t A B _ _ d1 d2 =>
    exact push (@Rule.sub Head n Γ t A B) empty (more d1 (one d2))
  | @conv n Γ t A B u _ _ h1 d1 d2 =>
    exact push (@Rule.conv Head n Γ t A B u) (one h1) (more d1 (one d2))
  | @refl n Γ a A _ d1 =>
    exact push (@Rule.refl Head n Γ a A) empty (one d1)
  | @symm n Γ a b A _ d1 =>
    exact push (@Rule.symm Head n Γ a b A) empty (one d1)
  | @trans n Γ a b c A _ _ d1 d2 =>
    exact push (@Rule.trans Head n Γ a b c A) empty (more d1 (one d2))
  | @convEq n Γ a b A B u _ _ h1 d1 d2 =>
    exact push (@Rule.convEq Head n Γ a b A B u) (one h1) (more d1 (one d2))
  | @subEq n Γ a b A B _ _ d1 d2 =>
    exact push (@Rule.subEq Head n Γ a b A B) empty (more d1 (one d2))
  | @headEq n Γ h h' A h1 _ _ d1 d2 =>
    exact push (@Rule.headEq Head n Γ h h' A) (one h1) (more d1 (one d2))
  | @piCong n Γ A A' B B' u v w _ h1 _ h2 h3 d1 d2 =>
    exact push (@Rule.piCong Head n Γ A A' B B' u v w) (more h1 (more h2 (one h3))) (more d1 (one d2))
  | @sigmaCong n Γ A A' B B' u v w _ h1 _ h2 h3 d1 d2 =>
    exact push (@Rule.sigmaCong Head n Γ A A' B B' u v w)
      (more h1 (more h2 (one h3))) (more d1 (one d2))
  | @idCong n Γ A A' a a' b b' u _ h1 _ _ d1 d2 d3 =>
    exact push (@Rule.idCong Head n Γ A A' a a' b b' u) (one h1) (more d1 (more d2 (one d3)))
  | @lamCong n Γ A body body' B u _ h1 _ d1 d2 =>
    exact push (@Rule.lamCong Head n Γ A body body' B u) (one h1) (more d1 (one d2))
  | @appCong n Γ f g a b A B _ _ d1 d2 =>
    exact push (@Rule.appCong Head n Γ f g a b A B) empty (more d1 (one d2))
  | @pairCong n Γ a a' b b' A B u _ h1 _ _ d1 d2 d3 =>
    exact push (@Rule.pairCong Head n Γ a a' b b' A B u) (one h1) (more d1 (more d2 (one d3)))
  | @fstCong n Γ p q A B _ d1 =>
    exact push (@Rule.fstCong Head n Γ p q A B) empty (one d1)
  | @sndCong n Γ p q A B _ d1 =>
    exact push (@Rule.sndCong Head n Γ p q A B) empty (one d1)
  | @reflCong n Γ a b A _ d1 =>
    exact push (@Rule.reflCong Head n Γ a b A) empty (one d1)
  | @betaPi n Γ A a body B u _ h1 _ _ d1 d2 d3 =>
    exact push (@Rule.betaPi Head n Γ A a body B u) (one h1) (more d1 (more d2 (one d3)))
  | @betaFst n Γ A a b B u _ h1 _ _ d1 d2 d3 =>
    exact push (@Rule.betaFst Head n Γ A a b B u) (one h1) (more d1 (more d2 (one d3)))
  | @betaSnd n Γ A a b B u _ h1 _ _ d1 d2 d3 =>
    exact push (@Rule.betaSnd Head n Γ A a b B u) (one h1) (more d1 (more d2 (one d3)))
  | @root n Γ left right A h1 _ _ d1 d2 =>
    exact push (@Rule.root Head n Γ left right A) (one h1) (more d1 (one d2))
  | @etaPi n Γ f g A B _ _ _ d1 d2 d3 =>
    exact push (@Rule.etaPi Head n Γ f g A B) empty (more d1 (more d2 (one d3)))
  | @etaSigma n Γ p q A B _ _ _ _ d1 d2 d3 d4 =>
    exact push (@Rule.etaSigma Head n Γ p q A B) empty (more d1 (more d2 (more d3 (one d4))))
  | @subEqual n Γ A B u _ h1 d1 =>
    exact push (@Rule.subEqual Head n Γ A B u) (one h1) (one d1)
  | @subUniv n Γ u v h1 =>
    exact push (@Rule.subUniv Head n Γ u v) (one h1) empty
  | @subPi n Γ A A' B B' u u' w _ h1 _ h2 _ h3 _ d1 d2 d3 d4 =>
    exact push (@Rule.subPi Head n Γ A A' B B' u u' w)
      (more h1 (more h2 (one h3))) (more d1 (more d2 (more d3 (one d4))))
  | @subSigma n Γ A A' B B' u u' _ h1 _ h2 _ _ d1 d2 d3 d4 =>
    exact push (@Rule.subSigma Head n Γ A A' B B' u u')
      (more h1 (one h2)) (more d1 (more d2 (more d3 (one d4))))
  | @subTrans n Γ A B C _ _ d1 d2 =>
    exact push (@Rule.subTrans Head n Γ A B C) empty (more d1 (one d2))

theorem written {Γ : Ctx Head n} {x : ATm Head n} {A : Tm Head n} (d : ATyped R Γ x A) :
    Derives (rules R) (.written Γ x A) := by
  induction d with
  | @headType n Γ h u h1 =>
    exact push (@Rule.writtenHeadType Head n Γ h u) (one h1) empty
  | @var n Γ i =>
    exact push (@Rule.writtenVar Head n Γ i) empty empty
  | @const n Γ name type u h1 t1 h2 =>
    exact push (@Rule.writtenConst Head n Γ name type u) (more h1 (one h2)) (one (core t1))
  | @piForm n Γ A B u v w _ h1 _ h2 h3 d1 d2 =>
    exact push (@Rule.writtenPiForm Head n Γ A B u v w) (more h1 (more h2 (one h3))) (more d1 (one d2))
  | @sigmaForm n Γ A B u v w _ h1 _ h2 h3 d1 d2 =>
    exact push (@Rule.writtenSigmaForm Head n Γ A B u v w)
      (more h1 (more h2 (one h3))) (more d1 (one d2))
  | @lamBare n Γ A body B u t1 h1 _ d2 =>
    exact push (@Rule.writtenLamBare Head n Γ A body B u) (one h1) (more (core t1) (one d2))
  | @lamTyped n Γ W A body B u v _ h1 t2 t3 h2 _ d1 d4 =>
    exact push (@Rule.writtenLamTyped Head n Γ W A body B u v)
      (more h1 (one h2)) (more d1 (more (core t2) (more (core t3) (one d4))))
  | @appElim n Γ g a A B _ _ d1 d2 =>
    exact push (@Rule.writtenAppElim Head n Γ g a A B) empty (more d1 (one d2))
  | @pairIntro n Γ a b A B u t1 h1 _ _ d2 d3 =>
    exact push (@Rule.writtenPairIntro Head n Γ a b A B u) (one h1) (more (core t1) (more d2 (one d3)))
  | @fstElim n Γ p A B _ d1 =>
    exact push (@Rule.writtenFstElim Head n Γ p A B) empty (one d1)
  | @sndElim n Γ p A B _ d1 =>
    exact push (@Rule.writtenSndElim Head n Γ p A B) empty (one d1)
  | @idForm n Γ A a b u _ h1 _ _ d1 d2 d3 =>
    exact push (@Rule.writtenIdForm Head n Γ A a b u) (one h1) (more d1 (more d2 (one d3)))
  | @reflIntro n Γ a A _ d1 =>
    exact push (@Rule.writtenReflIntro Head n Γ a A) empty (one d1)
  | @conv n Γ t A B u _ t2 h1 d1 =>
    exact push (@Rule.writtenConv Head n Γ t A B u) (one h1) (more d1 (one (core t2)))
  | @sub n Γ t A B _ t2 d1 =>
    exact push (@Rule.writtenSub Head n Γ t A B) empty (more d1 (one (core t2)))

theorem context {Γ : SourceContext Head n} (d : Γ.Formed R) :
    Derives (rules R) (.context Γ) := by
  induction d with
  | nil => exact push .empty empty empty
  | @snoc _ _ _ u _ ty hu ih =>
    exact push (.extend (u := u)) (one hu) (more ih (one (written ty)))

theorem complete (h : Meaning R q) : Derives (rules R) q := by
  cases q with
  | core _ => exact core h
  | written => exact written h
  | context => exact context h
  | has Γ x A =>
    obtain ⟨wf,⟨u,hu,form⟩,ty⟩ := h
    exact push (.judge (u := u)) (one hu)
      (more (context wf) (more (written form) (one (written ty))))
  | equal Γ x y A =>
    obtain ⟨wf,⟨u,hu,form⟩,left,right,eq⟩ := h
    have first := push (R := R) (Rule.judge (Γ := Γ) (u := u) (x := x) (A := A)) (one hu)
      (more (context wf) (more (written form) (one (written left))))
    exact push .compare empty (more first (more (written right) (one (core eq))))

/-- A witness is independent of the receiving signature. In particular
it can request an undeclared name or an incorrect root equation. -/
structure Witness (Head : Type) where
  tests : List (Requirement Head)
  premises : List (Question Head)
  conclusion : Question Head
  shape : Rule Head tests premises conclusion

variable [DecidableEq Head] (R : Rules Head) [DecidablePred (Holds R)]

def accepts (w : Witness Head) (ps : List (Question Head)) (q : Question Head) : Bool :=
  decide (w.conclusion = q ∧ w.premises = ps) && w.tests.all (fun t => decide (Holds R t))

theorem accepts_iff (w : Witness Head) :
    accepts R w ps q = true ↔ w.conclusion = q ∧ w.premises = ps ∧ ∀ t ∈ w.tests, Holds R t := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]

def interface : RuleWitness (rules R) where
  W := Witness Head
  isInstance := accepts R
  sound := by
    intro w ps q ok
    obtain ⟨rfl,rfl,good⟩ := (accepts_iff R w).mp ok
    exact ⟨_,⟨w.shape⟩,good⟩
  complete := by
    rintro ps q ⟨ts,⟨shape⟩,good⟩
    exact ⟨⟨ts,ps,q,shape⟩,(accepts_iff ..).mpr ⟨rfl,rfl,good⟩⟩

abbrev Tree (Head : Type) := Derivation (Question Head) (Witness Head)
abbrev Node (Head Origin : Type) := DerivationGraph.Node (Question Head) (Witness Head) Origin

def check (q : Question Head) (d : Tree Head) : Bool :=
  decide (d.concl = q) && d.valid (interface R)

theorem check_iff (q : Question Head) :
    Meaning R q ↔ ∃ d, check R q d = true := by
  constructor
  · intro h
    obtain ⟨d,ok,eq⟩ := Derives.exists_derivation (interface R) (complete h)
    refine ⟨d,?_⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨eq,ok⟩
  · rintro ⟨d,h⟩
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨rfl,ok⟩ := h
    exact sound (d.valid_sound (interface R) ok)

def checkGraph {Origin : Type} (q : Question Head) (ds : List (Node Head Origin)) (index : ℕ) : Bool :=
  match DerivationGraph.replay (interface R) ds with
  | none => false
  | some cache => decide (cache[index]? = some q)

theorem graph_iff {Origin : Type} (origin : Origin) (q : Question Head) :
    Meaning R q ↔ ∃ (ds : List (Node Head Origin)) (i : ℕ), checkGraph R q ds i = true := by
  rw [show Meaning R q ↔ Derives (rules R) q from ⟨complete,sound⟩,
    DerivationGraph.derives_iff_checked_graph (interface R) origin]
  constructor
  · rintro ⟨ds,cache,i,rep,hit⟩
    exact ⟨ds,i,by simp [checkGraph,rep,hit]⟩
  · rintro ⟨ds,i,ok⟩
    unfold checkGraph at ok
    split at ok
    · contradiction
    exact ⟨ds,_,i,by assumption,of_decide_eq_true ok⟩

/-- The order and multiplicity of checks are retained. The footprint
is for this proof, which need not be the only proof of the judgment. -/
def demands : Tree Head → List (Requirement Head)
  | .node _ w _ children => w.tests ++ (List.ofFn fun i => demands (children i)).flatten

variable {R S : Rules Head} [DecidablePred (Holds R)] [DecidablePred (Holds S)]

private theorem still_accepts {w : Witness Head} (ok : accepts R w ps q = true) :
    accepts S w ps q = true ↔ ∀ t ∈ w.tests, Holds S t := by
  obtain ⟨eq,order,_⟩ := (accepts_iff R w).mp ok
  simp only [accepts_iff,eq,order,true_and]

private theorem valid_revision {d : Tree Head} (ok : d.valid (interface R) = true) :
    d.valid (interface S) = true ↔ ∀ t ∈ demands d, Holds S t := by
  induction d with
  | node goal w k children ih =>
    simp only [Derivation.valid,Bool.and_eq_true,List.all_eq_true,List.forall_mem_ofFn_iff,id] at ok ⊢
    obtain ⟨first,later⟩ := ok
    refine Iff.trans (and_congr (still_accepts (R := R) (S := S) (w := w) first)
      (forall_congr' fun i => ih i (later i))) ?_
    rw [demands,List.forall_mem_append]
    refine and_congr Iff.rfl ?_
    constructor
    · intro all t present
      obtain ⟨ts,mem,here⟩ := List.mem_flatten.mp present
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      exact all i t here
    · intro all i t here
      exact all t (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,here⟩)

/-- The receiver need only check the signature questions asked by
an already accepted article. This includes failed transfers. -/
theorem check_revision {d : Tree Head} (ok : check R q d = true) :
    check S q d = true ↔ ∀ t ∈ demands d, Holds S t := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  exact (and_iff_right ok.1).trans (valid_revision ok.2)

variable {Origin : Type} {ds : List (Node Head Origin)}

def graphDemands (ds : List (Node Head Origin)) : List (Requirement Head) :=
  ds.flatMap fun d => d.witness.tests

open DerivationGraph (replayFrom)

private theorem replay_revision {start final : Array (Question Head)}
    (ok : replayFrom (interface R) start ds = some final) (next : Array (Question Head)) :
    replayFrom (interface S) start ds = some next ↔
      next = final ∧ ∀ t ∈ graphDemands ds, Holds S t := by
  induction ds generalizing start with
  | nil =>
    cases ok
    simp [replayFrom,graphDemands,eq_comm]
  | cons d ds ih =>
    change (d.replay (interface R) start).bind
      (fun step => replayFrom (interface R) step ds) = some final at ok
    change (d.replay (interface S) start).bind
      (fun step => replayFrom (interface S) step ds) = some next ↔ _
    obtain ⟨step,now,later⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ps,look,first,rfl⟩ :=
      (DerivationGraph.Node.replay_eq_some_iff (interface R) start step d).mp now
    have test := still_accepts (R := R) (S := S) (w := d.witness)
      (ps := ps) (q := d.conclusion) first
    rw [show graphDemands (d :: ds) = d.witness.tests ++ graphDemands ds from rfl,
      List.forall_mem_append]
    constructor
    · intro yes
      obtain ⟨_,one,rest⟩ := Option.bind_eq_some_iff.mp yes
      obtain ⟨ps',here,holds,rfl⟩ :=
        (DerivationGraph.Node.replay_eq_some_iff (interface S) start _ d).mp one
      cases Option.some.inj (look.symm.trans here)
      obtain ⟨eq,ok⟩ := (ih later).mp rest
      exact ⟨eq,test.mp holds,ok⟩
    · rintro ⟨rfl,here,rest⟩
      refine Option.bind_eq_some_iff.mpr ⟨start.push d.conclusion,?_,(ih later).mpr ⟨rfl,rest⟩⟩
      exact (DerivationGraph.Node.replay_eq_some_iff (interface S) start _ d).mpr
        ⟨ps,look,test.mpr here,rfl⟩

/-- All supplied nodes must be well formed, including those outside
the chosen root's ancestry. No expansion of shared subgraphs is needed. -/
theorem graph_revision {i : ℕ} (ok : checkGraph R q ds i = true) :
    checkGraph S q ds i = true ↔ ∀ t ∈ graphDemands ds, Holds S t := by
  unfold checkGraph at ok ⊢
  cases old : DerivationGraph.replay (interface R) ds with
  | none => simp [old] at ok
  | some cache =>
    rw [old] at ok
    have iff (next) := replay_revision (R := R) (S := S) (ds := ds) (start := #[]) old next
    cases revised : DerivationGraph.replay (interface S) ds with
    | none =>
      refine ⟨fun h => by contradiction,fun good => ?_⟩
      have yes : DerivationGraph.replay (interface S) ds = some cache := (iff cache).mpr ⟨rfl,good⟩
      rw [revised] at yes
      contradiction
    | some result =>
      obtain ⟨rfl,good⟩ := (iff result).mp revised
      exact ⟨fun _ => good,fun _ => ok⟩

omit [DecidableEq Head] [DecidablePred (Holds R)] [DecidablePred (Holds S)] in
theorem Holds.mono (sub : RulesSub R S) {t : Requirement Head} (ok : Holds R t) : Holds S t := by
  cases t with
  | headTyping => exact sub.headTyping ok
  | isUniverse => exact sub.isUniverse ok
  | headEq => exact sub.headEq ok
  | join => exact sub.join ok
  | cumulative => exact sub.cumulative ok
  | lookup => exact sub.constantType ok
  | root => exact sub.computation ok

theorem graph_mono (sub : RulesSub R S) {i : ℕ} (ok : checkGraph R q ds i = true) :
    checkGraph S q ds i = true := by
  apply (graph_revision ok).mpr
  exact fun t h => Holds.mono sub ((graph_revision (S := R) ok).mp ok t h)

/-! ## Moving one claim out of a larger article -/

open Mettapedia.Logic.TierZero.CheckedProofSlice
  (live retained exportRoot export_iff emitted_rows Closed least_closed earlier_replay)

def testsOn (ds : List (Node Head Origin)) (keep : Finset ℕ) : List (Requirement Head) :=
  (retained (fun i => decide (i ∈ keep)) 0 ds).flatMap fun row => row.2.1.tests

def support (ds : List (Node Head Origin)) (i : ℕ) := testsOn ds (live {i} 0 ds)

/-- The origin checks every supplied node. Only the ancestors and the
requested root, with their original multiplicities, reach the receiver. -/
def migrate (R S : Rules Head) [DecidablePred (Holds R)] [DecidablePred (Holds S)]
    (q : Question Head) (ds : List (Node Head Origin)) (i : ℕ) : Bool :=
  match exportRoot (interface R) ds i with
  | none => false
  | some (rows,k) => checkGraph S q rows k

private theorem unique_goal {i : ℕ} {a b : Question Head}
    (first : checkGraph R a ds i = true) (next : checkGraph S b ds i = true) : a = b := by
  unfold checkGraph at first next
  split at first
  · contradiction
  rename_i c done
  split at next
  · contradiction
  rename_i e step
  have eq := ((replay_revision (R := R) (S := S) (start := #[]) (ds := ds) done e).mp step).1
  subst e
  exact Option.some.inj ((of_decide_eq_true first).symm.trans (of_decide_eq_true next))

variable {i : ℕ} {small : List (Node Head Origin)} {k : ℕ}

private theorem exported (out : exportRoot (interface R) ds i = some (small,k)) :
    ∃ a, checkGraph R a ds i = true ∧ checkGraph R a small k = true ∧
      graphDemands small = support ds i := by
  obtain ⟨_,_,a,orig,short,old,found⟩ :=
    Mettapedia.Logic.TierZero.CheckedProofSlice.checked (interface R) _ ds i small k out
  refine ⟨a,by simp [checkGraph,DerivationGraph.replay,orig,old],
    by simp [checkGraph,DerivationGraph.replay,short,found],?_⟩
  let keep := fun j => decide (j ∈ live {i} 0 ds)
  unfold exportRoot Mettapedia.Logic.TierZero.CheckedProofSlice.slice at out
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rows,ids⟩,emitted,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,_,eq⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj eq
  have same := emitted_rows keep #[] 0 ds small ids emitted
  have projection := congrArg
    (List.flatMap fun row : Question Head × Witness Head × Origin => row.2.1.tests) same
  rw [List.flatMap_map] at projection
  exact projection

/-- A rejected submission cannot be rescued by discarding its bad
suffix. After admission, withdrawal of an unused declaration is harmless. -/
theorem migrate_iff :
    migrate R S q ds i = true ↔ checkGraph R q ds i = true ∧ ∀ t ∈ support ds i, Holds S t := by
  unfold migrate
  cases h : exportRoot (interface R) ds i with
  | none =>
    refine ⟨fun bad => by contradiction,fun ⟨ok,_⟩ => ?_⟩
    unfold checkGraph at ok
    split at ok
    · contradiction
    rename_i c rep
    have yes := (export_iff (interface R) ds i).mpr ⟨c,q,rep,of_decide_eq_true ok⟩
    simp [h] at yes
  | some pair =>
    obtain ⟨rows,j⟩ := pair
    obtain ⟨a,old,checked,needs⟩ := exported (R := R) (ds := ds) h
    constructor
    · intro accepted
      have eq := unique_goal (R := R) (S := S) checked (b := q) accepted
      subst a
      rw [← needs]
      exact ⟨old,(graph_revision checked).mp accepted⟩
    · rintro ⟨ok,good⟩
      have eq := unique_goal old ok
      subst a
      rw [← needs] at good
      exact (graph_revision checked).mpr good

omit [DecidableEq Head] in
private theorem testsOn_mono {a b : Finset ℕ} (inc : a ⊆ b) :
    testsOn ds a ⊆ testsOn ds b := by
  have subset (atRow : ℕ) :
      retained (fun j => decide (j ∈ a)) atRow ds ⊆
        retained (fun j => decide (j ∈ b)) atRow ds := by
    induction ds generalizing atRow with
    | nil => exact List.Subset.refl _
    | cons d ds ih =>
      by_cases h : atRow ∈ a
      · simp only [retained,decide_eq_true_eq,h,inc h,↓reduceIte]
        exact List.cons_subset_cons _ (ih _)
      · by_cases k : atRow ∈ b
        · simp only [retained,decide_eq_true_eq,h,k,↓reduceIte]
          exact fun _ mem => List.mem_cons_of_mem _ (ih _ mem)
        · simpa only [retained,decide_eq_true_eq,h,k,↓reduceIte]
            using ih (atRow+1)
  intro x mem
  obtain ⟨row,kept,used⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨row,subset _ kept,used⟩

/-- Among all slices of this proof closed under its actual parent
references, if any slice meets the receiver's conditions, the computed
one does. Different proofs of the same claim may have different needs. -/
theorem migrate_optimal :
    migrate R S q ds i = true ↔ checkGraph R q ds i = true ∧
      ∃ mask : Finset ℕ, i ∈ mask ∧ Closed mask 0 ds ∧ ∀ t ∈ testsOn ds mask, Holds S t := by
  rw [migrate_iff]
  apply and_congr_right
  intro ok
  unfold checkGraph at ok
  split at ok
  · contradiction
  rename_i cache ran
  have earlier := earlier_replay (interface R) ds #[] cache ran
  obtain ⟨includes,closed,least⟩ := least_closed {i} 0 ds earlier
  constructor
  · exact fun all => ⟨_,includes (Finset.mem_singleton_self i),closed,all⟩
  · rintro ⟨keep,root,wf,all⟩ t mem
    exact all t (testsOn_mono (least keep (Finset.singleton_subset_iff.mpr root) wf) mem)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.DeclarativeArticles
