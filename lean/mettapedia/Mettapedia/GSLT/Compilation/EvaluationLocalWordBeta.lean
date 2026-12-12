module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWords
public import Mettapedia.GSLT.Compilation.EvaluationAddressedSource

/-! # The root test for local words over a beta presentation

The source rule supplies the two constructor names, both captures and
their use in the reduct. Reading a complete root frontier then requires
only a shape test. A successful attempt recovers the ordered reference
witness and uses the ordinary capture-avoiding substitution under binders.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.Beta
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Substitution
open EvaluationAddressedClauses (captureConvention)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)

structure Names where
  application : String
  abstraction : String
  body : String
  arg : String
  functionLast : Bool := false
  deriving Repr, DecidableEq

def Names.app (n : Names) (f a : Pattern) := Pattern.apply n.application (if n.functionLast then [a,f] else [f,a])
def Names.left (n : Names) := n.app (.apply n.abstraction [.lambda none (.fvar n.body)]) (.fvar n.arg)
def Names.right (n : Names) := Pattern.subst (.fvar n.body) (.fvar n.arg)
def Names.captures (n : Names) (b a : Pattern) : Bindings :=
  if n.functionLast then [(n.body,b),(n.arg,a)] else [(n.arg,a),(n.body,b)]

def shape : Pattern → Option Names
  | .apply f [.apply g [.lambda none (.fvar b)],.fvar a] => some ⟨f,g,b,a,false⟩
  | .apply f [.fvar a,.apply g [.lambda none (.fvar b)]] => some ⟨f,g,b,a,true⟩
  | _ => none

private theorem shape_iff (p : Pattern) (n : Names) : shape p = some n ↔ p = n.left := by
  constructor
  · intro got
    unfold shape at got
    split at got <;> first | contradiction | (cases got; rfl)
  · rintro rfl
    cases n with | mk f g b a swapped => cases swapped <;> rfl

def read (r : RewriteRule) : Option Names := do
  let n ← shape r.left
  if n.application ≠ n.abstraction ∧ n.body ≠ n.arg ∧ r.right = n.right ∧ r.premises = [] ∧ captureConvention r = true
    then some n else none

def Recognizes (r : RewriteRule) (n : Names) := r.left = n.left ∧ r.right = n.right ∧
  n.application ≠ n.abstraction ∧ n.body ≠ n.arg ∧ r.premises = [] ∧ captureConvention r = true

theorem read_iff (r : RewriteRule) (n : Names) : read r = some n ↔ Recognizes r n := by
  constructor
  · intro h
    obtain ⟨names,got,success⟩ := Option.bind_eq_some_iff.mp h
    split at success
    next ok =>
      cases success
      exact ⟨(shape_iff ..).mp got,ok.2.2.1,ok.1,ok.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
    next => contradiction
  · rintro ⟨lhs,rhs,labels,keys,empty,cap⟩
    exact Option.bind_eq_some_iff.mpr ⟨n,(shape_iff ..).mpr lhs,ite_eq_left ⟨labels,keys,rhs,empty,cap⟩⟩

def body? (label : String) : Pattern → Option (Option String × Pattern)
  | .apply h [.lambda display body] => if label = h then some (display,body) else none
  | _ => none

def redex? (n : Names) : Pattern → Option (Option String × Pattern × Pattern)
  | .apply h [x,y] => do
    guard (h == n.application)
    let (f,a) := if n.functionLast then (y,x) else (x,y)
    let (display,b) ← body? n.abstraction f
    return (display,b,a)
  | _ => none

private theorem body_iff (h : String) (t b : Pattern) (nm : Option String) :
    body? h t = some (nm,b) ↔ t = .apply h [.lambda nm b] := by
  constructor
  · intro read
    unfold body? at read
    split at read
    next =>
      split at read
      next eq => cases eq; cases read; rfl
      next => contradiction
    next => contradiction
  · rintro rfl; simp [body?]

theorem redex_iff (n : Names) (t body arg : Pattern) (nm : Option String) :
    redex? n t = some (nm,body,arg) ↔ t = n.app (.apply n.abstraction [.lambda nm body]) arg := by
  cases n with
  | mk app abs bn an swapped =>
    cases swapped <;> constructor
    all_goals try (rintro rfl; simp [redex?,Names.app,body?,guard])
    all_goals
      intro got
      unfold redex? at got
      split at got
      next h x y =>
        by_cases hit : h = app
        · subst h
          simp only [beq_self_eq_true,guard,bind,Option.bind_some,Bool.false_eq_true,ite_true,ite_false,
            pure,Option.bind_eq_some_iff,Option.some.injEq] at got
          obtain ⟨⟨d,b⟩,found,eq⟩ := got
          cases eq
          rw [(body_iff ..).mp found]; rfl
        · simp [hit,guard] at got
      next => contradiction

def contractum (n : Names) (t : Pattern) : List (Witness × Pattern) :=
  match redex? n t with
  | some (_,b,a) => [(.rule 0 (n.captures b a) [],instantiateBVar a b)]
  | none => []

/-- The runtime's head-only discriminator reads the same function in
either layout. A constructor purporting to be an abstraction must really
contain one binder. Raw malformed terms explain the need for this check. -/
def BinderShape (n : Names) (f : Pattern) := ∀ xs, f = .apply n.abstraction xs →
  ∃ (label : Option String) (body : Pattern), xs = [.lambda label body]

def headReady (n : Names) : Pattern → Bool
  | .apply h _ => h == n.abstraction
  | _ => false

theorem present_iff (n : Names) (t : Pattern) :
    (contractum n t).isEmpty = false ↔ ∃ nm b a, t = n.app (.apply n.abstraction [.lambda nm b]) a := by
  constructor
  · intro nonempty
    cases red : redex? n t with
    | none => simp [contractum,red] at nonempty
    | some triple => obtain ⟨nm,b,a⟩ := triple; exact ⟨nm,b,a,(redex_iff ..).mp red⟩
  · rintro ⟨nm,b,a,rfl⟩
    simp [contractum,(redex_iff ..).mpr (show n.app (.apply n.abstraction [.lambda nm b]) a = _ from rfl)]

private theorem app_inj (n : Names) (f a g b : Pattern) : n.app f a = n.app g b ↔ f = g ∧ a = b := by
  cases h : n.functionLast <;> simp [Names.app,h,and_comm]

theorem head_exact_iff (n : Names) (f a : Pattern) :
    (headReady n f = true ↔ (contractum n (n.app f a)).isEmpty = false) ↔ BinderShape n f := by
  rw [present_iff]
  simp only [app_inj]
  constructor
  · intro exact_ xs eq
    obtain ⟨nm,b,_,body,_⟩ := exact_.mp (by simp [eq,headReady])
    exact ⟨nm,b,(Pattern.apply.inj (eq.symm.trans body)).2⟩
  · intro shape
    constructor
    · cases f with
      | apply h xs =>
        intro ready
        obtain rfl : h = n.abstraction := by simpa [headReady] using ready
        obtain ⟨nm,b,rfl⟩ := shape xs rfl
        exact ⟨nm,b,a,rfl,rfl⟩
      | _ => simp [headReady]
    · rintro ⟨nm,b,_,rfl,_⟩; simp [headReady]

private theorem app_match (n : Names) (b a : Pattern) (display : Option String) (different : n.body ≠ n.arg) :
    matchPattern n.left (n.app (.apply n.abstraction [.lambda display b]) a) = [n.captures b a] := by
  cases n with
  | mk f g body arg swap =>
    change body ≠ arg at different
    cases swap <;> simp [Names.left,Names.app,Names.captures,matchPattern,matchArgs,mergeBindings,different,Ne.symm different]

private theorem noBody (n : Names) (t : Pattern) (miss : body? n.abstraction t = none) :
    matchPattern (.apply n.abstraction [.lambda none (.fvar n.body)]) t = [] := by
  cases t with
  | apply h xs =>
    by_cases same : n.abstraction = h
    · subst h
      cases xs with
      | nil => simp [matchPattern]
      | cons x xs =>
        cases xs with
        | cons => simp [matchPattern]
        | nil =>
          cases x <;> first | solve | simp [matchPattern,matchArgs] | simp [body?] at miss
    · simp [matchPattern,same]
  | _ => simp [matchPattern]

private theorem root_false (n : Names) (t : Pattern) (miss : redex? n t = none) :
    matchPattern n.left t = [] := by
  cases t with
  | apply c args =>
    by_cases same : n.application = c
    · subst c
      cases args with
      | nil => cases sw : n.functionLast <;> simp [Names.left,Names.app,sw,matchPattern]
      | cons x xs =>
        cases xs with
        | nil => cases sw : n.functionLast <;> simp [Names.left,Names.app,sw,matchPattern]
        | cons y ys =>
          cases ys with
          | cons => cases sw : n.functionLast <;> simp [Names.left,Names.app,sw,matchPattern]
          | nil =>
            cases sw : n.functionLast
            · cases check : body? n.abstraction x with
              | some pair => simp [redex?,guard,sw,check] at miss
              | none => simp only [Names.left,Names.app,sw,Bool.false_eq_true,ite_false,matchPattern,
                  beq_self_eq_true,Bool.and_self,ite_true,List.length_cons,List.length_nil,matchArgs,noBody n x check,List.flatMap_nil]
            · cases check : body? n.abstraction y with
              | some pair => simp [redex?,guard,sw,check] at miss
              | none => simp [Names.left,Names.app,sw,matchPattern,matchArgs,noBody n y check]
    · cases sw : n.functionLast <;> simp [Names.left,Names.app,sw,matchPattern,same]
  | _ => cases sw : n.functionLast <;> simp [Names.left,Names.app,sw,matchPattern]

private theorem fire_iff {n : Names} {r : RewriteRule} (ok : Recognizes r n)
    (call : Pattern → EvaluationPremiseMachine.Answers) (t : Pattern) :
    (EvaluationPremiseMachine.Clause.mk r []).fire 0 call t = contractum n t := by
  obtain ⟨lhs,rhs,_,keys,empty,cap⟩ := ok
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp cap
  unfold EvaluationPremiseMachine.Clause.fire
  rw [matchRule_eq_matchPattern left,lhs]
  cases red : redex? n t with
  | none => simp [root_false n t red,contractum,red]
  | some triple =>
    obtain ⟨label,body,arg⟩ := triple
    obtain rfl := (redex_iff ..).mp red
    rw [app_match n body arg label keys]
    rw [contractum,red]
    cases sw : n.functionLast <;> simp [EvaluationPremiseMachine.resume,ruleReduct?_of_readsByCapture right,
      lhs,rhs,Names.left,Names.right,Names.app,Names.captures,sw,empty,applyBindingsScoped,captureSites,captureSitesOf,
      captureDepth,captureDepthList,keys,Ne.symm keys,liftBVars_zero]

theorem scan (p : Program) {r : RewriteRule} {n : Names} (rows : p.presentation.rewrites = [r])
    (recognized : read r = some n) (t : Pattern) : p.interface.roots t = contractum n t := by
  have ok := (read_iff ..).mp recognized
  have empty := ok.2.2.2.2.1
  have depth : 0 < sourceHeight t := by cases t <;> simp [sourceHeight]
  have ordinary : EvaluationPremiseMachine.Admitted p.presentation := by
    intro rule member
    rw [rows,List.mem_singleton] at member
    subst rule
    simp [EvaluationPremiseMachine.requests?,empty]
  have same : p.source.roots.run t = EvaluationPremiseMachine.run (EvaluationPremiseMachine.table p.presentation) t := by
    cases p.source.roots with
    | ordinary => rfl
    | captured => exact (EvaluationPremiseMachine.runAt_eq _ .empty ordinary _ _).symm
  change p.source.roots.run t = _
  rw [same]
  unfold EvaluationPremiseMachine.run
  cases fuel : sourceHeight t with
  | zero => omega
  | succ k =>
    simp [EvaluationPremiseMachine.runAt,EvaluationPremiseMachine.scan,EvaluationPremiseMachine.table,
      rows,EvaluationPremiseMachine.row?,EvaluationPremiseMachine.requests?,empty,fire_iff ok]

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.Beta
