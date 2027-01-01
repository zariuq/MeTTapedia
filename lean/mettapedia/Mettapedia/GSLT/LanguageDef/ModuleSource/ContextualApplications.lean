module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications

/-!
# Reading a written contextual application

A formal applied to arguments has a result sort, a telescope, and a
substitution for that occurrence. The arguments belong to the occurrence,
including in a quantified premise or a relation field. The reader keeps
the original binder labels and checks readback of the whole rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualApplications

open Mettapedia.OSLF.MeTTaIL
open Syntax RuleBinding

/-- Split at the actual application arity. The result can itself be
a function. -/
def splitType : Nat → TypeExpr → Option (List TypeExpr × TypeExpr)
  | 0, t => some ([],t)
  | n+1, .arrow a b => (splitType n b).map fun (ds,result) => (a :: ds,result)
  | _, _ => none

theorem split_type {n t ds result} (h : splitType n t = some (ds,result)) :
    ds.length = n ∧ ds.foldr TypeExpr.arrow result = t := by
  induction n generalizing t ds with
  | zero => cases h; exact ⟨rfl,rfl⟩
  | succ n ih =>
    cases t with
    | arrow a b =>
      obtain ⟨⟨xs,u⟩,ok,eq⟩ := Option.map_eq_some_iff.mp h
      cases eq
      obtain ⟨length,original⟩ := ih ok
      exact ⟨congrArg Nat.succ length,congrArg (TypeExpr.arrow a) original⟩
    | _ => cases h

abbrev Read := StateT (List MetavariableOccurrence) (Except String)

mutual
def term (locals : List String) (site : RulePatternSite) (path : List Nat) : Pattern → Read Pattern
  | .apply op args => do
    if op == Pattern.evalHead then
      if let .fvar name :: xs := args then
        if !locals.contains name && !xs.isEmpty then
          modify (⟨name,site,path,xs⟩ :: ·)
          return .fvar name
    return .apply op (← terms locals site path 0 args)
  | .lambda hint body => return .lambda hint (← term locals site (path ++ [0]) body)
  | .multiLambda count hints body =>
    return .multiLambda count hints (← term locals site (path ++ [0]) body)
  | .subst body value =>
    return .subst (← term locals site (path ++ [0]) body) (← term locals site (path ++ [1]) value)
  | .collection k xs tail => return .collection k (← terms locals site path 0 xs) tail
  | p => return p
termination_by structural p => p

def terms (locals : List String) (site : RulePatternSite) (path : List Nat) (i : Nat) :
    List Pattern → Read (List Pattern)
  | [] => return []
  | x::xs => return (← term locals site (path ++ [i]) x) :: (← terms locals site path (i+1) xs)
termination_by structural xs => xs
end

def premise (i q : Nat) (locals : List String) : Premise → Read Premise
  | .freshness c =>
    return .freshness ⟨c.varName,← term locals (.premise i q 0) [] c.term⟩
  | .congruence s t =>
    return .congruence (← term locals (.premise i q 0) [] s) (← term locals (.premise i q 1) [] t)
  | .scopedStep p => do
    let s ← term locals (.premise i q 0) [] p.source
    let t ← term locals (.premise i q 1) [] p.target
    return .scopedStep {p with source := s, target := t}
  | .relationQuery j args => do
    let args ← args.zipIdx.mapM fun (arg,n) => term locals (.premise i q n) [] arg
    return .relationQuery j args
  | .forAll xs x p => return .forAll xs x (← premise i (q+1) (x::locals) p)

def signature (uses : List MetavariableOccurrence) (x : String × TypeExpr) :
    Except String ((String × TypeExpr) × (String × List TypeExpr)) := do
  let fields := uses.filter fun p => p.name == x.1
  let k := (fields.head?.map (·.arguments.length)).getD 0
  unless fields.all (fun o => o.arguments.length == k) do
    throw s!"inconsistent application arity of {x.1}"
  let some (ds,t) := splitType k x.2 | throw s!"too many arguments to {x.1}"
  return ((x.1,t),(x.1,ds))

/-- A rewrite has a distinguished input. The two sides of a law
are peers. A plain name occurring below binders keeps the implicit
capture convention. Only a written application fixes its own arity. -/
inductive Endpoints where
  | rewrite
  | equation

def Endpoints.parameter (kind : Endpoints) (left right : Pattern) (x : String) : Bool :=
  match kind with
  | .rewrite => Match.captureDepth x 0 left == some 0
  | .equation => Match.captureDepth x 0 left == some 0 && Match.captureDepth x 0 right == some 0

theorem equation_parameter (left right : Pattern) (x : String) :
    Endpoints.equation.parameter left right x = Endpoints.equation.parameter right left x :=
  Bool.and_comm ..

def collect (kind : Endpoints) (r : RewriteRule) : Read RewriteRule := do
  let ps ← r.premises.zipIdx.mapM fun (p,i) => premise i 0 [] p
  let l ← term [] .left [] r.left
  let t ← term [] .right [] r.right
  let uses := (← get).reverse
  if uses.isEmpty then return r
  let pairs ← (r.typeContext.mapM (signature uses) : Except String _)
  -- A plain variable beneath a binder captures its local context.
  -- Installing a nullary telescope here would wrongly require a closed value.
  let deps := (pairs.map Prod.snd).filter fun (x,ds) =>
    !ds.isEmpty || (uses.any fun o => o.name == x) || kind.parameter l t x
  let spec : RuleBindingSpec := ⟨deps,uses⟩
  return ⟨r.name,pairs.map Prod.fst,ps,l,t,some spec⟩

/-- The spelling recovered by applying the formals of a declaration
at their recorded positions, including all argument terms. -/
def readback (r : RewriteRule) : Except String RewriteRule := do
  let p ← DeclaredApplications.prepare r
  return {p.rule with name := r.name, bindings := none}

/-- A formal occurring in an argument has no separate address on the
outer syntax tree. It still has a declaration and must receive its own
arguments at that use. The expected sort, when known from an enclosing
formal, concerns the result after those arguments. -/
structure OperandUse where
  name : String
  arity : Nat
  expected : Option TypeExpr
  deriving DecidableEq

def localNames (r : RewriteRule) : RulePatternSite → List String
  | .premise i q _ => (r.premises[i]?.map (fun p =>
      (LanguageDef.Source.premiseForAllParams p).take q)).getD []
  | _ => []

def codomain : Option TypeExpr → Option TypeExpr
  | some (.arrow _ b) => some b
  | _ => none

def element : Option TypeExpr → Option TypeExpr
  | some (.collection _ t) => some t
  | _ => none

mutual
def inside (b : RuleBindingSpec) (expected : Option TypeExpr) : Pattern → List OperandUse
  | .bvar _ => []
  | .fvar x => [⟨x,0,expected⟩]
  | .apply op (.fvar x :: xs) =>
    if op = Pattern.evalHead then
      ⟨x,xs.length,expected⟩ :: insideList b ((dependencies? b x).getD []) xs
    else ⟨x,0,none⟩ :: insideList b [] xs
  | .apply _ args => insideList b [] args
  | .lambda _ t | .multiLambda _ _ t => inside b (codomain expected) t
  | .subst t u => inside b expected t ++ inside b none u
  | .collection _ xs tail =>
    let fields := (element expected).map (fun t => List.replicate xs.length t)
    insideList b (fields.getD []) xs ++ tail.toList.map fun x => ⟨x,0,expected⟩
termination_by structural p => p

def insideList (b : RuleBindingSpec) (types : List TypeExpr) :
    List Pattern → List OperandUse
  | [] => []
  | x :: xs => inside b types.head? x ++ insideList b types.tail xs
termination_by structural xs => xs
end

def operands (b : RuleBindingSpec) (o : MetavariableOccurrence) :=
  insideList b ((dependencies? b o.name).getD []) o.arguments

/-- Names local to a collection are lexical values. An omitted
dependency entry is also an unapplied value. Constructor arguments
whose sorts depend on the language are checked in typed formation. -/
def OperandUse.agrees (u : OperandUse) (r : RewriteRule) (b : RuleBindingSpec)
    (site : RulePatternSite) : Bool :=
  if (localNames r site).contains u.name then u.arity == 0
  else
    u.arity == ((dependencies? b u.name).getD []).length &&
      u.expected.all (fun a => (r.typeContext.lookup u.name).all (· == a))

def validOperands (r : RewriteRule) : Bool :=
  r.bindings.all fun b =>
    b.occurrences.all fun o => (operands b o).all (fun u => u.agrees r b o.site)

theorem operands_iff {r : RewriteRule} {b : RuleBindingSpec} (someSpec : r.bindings = some b) :
    validOperands r ↔ ∀ o ∈ b.occurrences, ∀ u ∈ operands b o,
      if u.name ∈ localNames r o.site then u.arity = 0 else
        u.arity = ((dependencies? b u.name).getD []).length ∧
        ∀ a, u.expected = some a → ∀ t, r.typeContext.lookup u.name = some t → t = a := by
  simp only [validOperands,someSpec,Option.all_some,List.all_eq_true,OperandUse.agrees,
    List.contains_iff_mem]
  refine forall_congr' fun o => forall_congr' fun _ => forall_congr' fun u =>
    forall_congr' fun _ => ?_
  split <;> simp [beq_iff_eq,Option.all_eq_true]

theorem operand_arity {r : RewriteRule} {b : RuleBindingSpec} {o : MetavariableOccurrence}
    {u : OperandUse} {ds} (ok : validOperands r) (someSpec : r.bindings = some b)
    (site : o ∈ b.occurrences) (nested : u ∈ operands b o)
    (ambient : u.name ∉ localNames r o.site) (declared : dependencies? b u.name = some ds) :
    u.arity = ds.length := by
  have found := (operands_iff someSpec).mp ok o site u nested
  rw [ite_eq_right ambient,declared,Option.getD_some] at found
  exact found.1

def addressed (kind : Endpoints) (r : RewriteRule) : Except String RewriteRule := do
  if r.bindings.isSome then return r
  let (s,_) ← (collect kind r).run []
  if s.bindings.isNone then return r
  let restored ← readback s
  unless restored = r do throw s!"the application sites of {r.name} do not recover its written rule"
  return s

def lowerAt (kind : Endpoints) (r : RewriteRule) : Except String RewriteRule := do
  let s ← addressed kind r
  unless validOperands s do
    throw s!"an argument in {r.name} disagrees with a formal's telescope or result sort"
  return s

def lower := lowerAt .rewrite

theorem lower_ok {kind : Endpoints} {r s : RewriteRule} (h : lowerAt kind r = .ok s) :
    addressed kind r = .ok s ∧ validOperands s := by
  unfold lowerAt at h
  cases k : addressed kind r with
  | error msg => simp [k,bind,Except.bind] at h
  | ok t =>
    simp only [k,bind,Except.bind] at h
    split at h
    · obtain rfl := Except.ok.inj h
      exact ⟨rfl,by assumption⟩
    · contradiction

/-- An annotation preserves a rule exactly, or its checked application
at each site reconstructs the written version. -/
inductive Represents (r : RewriteRule) : RewriteRule → Prop
  | unchanged : Represents r r
  | application (s : RewriteRule) : readback s = .ok r → Represents r s

theorem represents {kind : Endpoints} {r s : RewriteRule} (h : lowerAt kind r = .ok s) : Represents r s := by
  have h := (lower_ok h).1
  unfold addressed at h
  split at h
  · cases h; exact .unchanged
  cases k : (collect kind r).run [] with
  | error e => simp [k,bind,Except.bind] at h
  | ok pair =>
    obtain ⟨q,xs⟩ := pair
    simp only [k,bind,Except.bind] at h
    split at h
    · cases h; exact .unchanged
    cases checked : readback q with
    | error e => simp [checked] at h
    | ok t =>
      simp only [checked] at h
      split at h
      · rename_i recovered
        subst t
        cases h
        exact .application _ checked
      · cases h

#print axioms split_type
#print axioms represents
#print axioms operand_arity

end Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualApplications
