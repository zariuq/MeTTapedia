module

public import Mettapedia.GSLT.LanguageDef.SchemaAddresses
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationContexts

/-!
# Recovering written applications from intrinsic occurrences

The projection of a term records a formal and its arguments separately.
Read them in occurrence order to recover a written application. A locally
quantified variable is already in scope. A collection rest consumes its
own occurrence after the explicit members.

This operation reads the intrinsic term and its application list alone.
It agrees with the source operation that looks up each argument by
address in the written declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationReadback

open Mettapedia.OSLF.MeTTaIL
open Syntax
open CaptureBindingSpec (spineOccurrences spineOccurrencesList)
open RuleBinding (arguments? dependencies?)
open DeclaredApplications (Read Uses applyAt)
open SchemaReadback

variable {l : LanguageDef.Source} {r : RewriteRule} {b : RuleBindingSpec}
  {c : Convention} {locals : List String} {site : RulePatternSite}

def supplied (locals : List String) (x : String) (args : Option (List Pattern)) : List Pattern :=
  if x ∈ locals then [] else args.getD []

/-- A lexical capture contributes an actual spine to the intrinsic
term. Its source spelling omits those arguments. Quantified names
shadow both lexical captures and explicitly applied formals. -/
structure InScope (r : RewriteRule) (b : RuleBindingSpec) (c : Convention) (locals : List String) : Prop where
  lexical : c.members = some c.locals
  visible : ∀ node, supplied c.locals node.occurrence.name (c.actual node) =
    supplied locals node.occurrence.name (declared r b node)

theorem initial : InScope r b (statedUses r b) [] := ⟨rfl,fun _ => rfl⟩

theorem mixed (D : EquationSemantics.BinderScope) : InScope r b (mixedUses r b D) [] := by
  refine ⟨rfl,fun node => ?_⟩
  by_cases h : RuleBinding.implicitCapture r b node.occurrence.name
  · simp [supplied,Convention.locals,mixedUses,mem_implicitNames,h,declared,
      arguments?,implicit_missing h]
  · simp [supplied,Convention.locals,mixedUses,mem_implicitNames,h]

theorem InScope.under (h : InScope r b c locals) (x : String) (Δ : List TypeExpr) :
    InScope r b (c.under x Δ) (x :: locals) := by
  have visible : (c.under x Δ).locals = x :: c.locals := by
    change (c.members.map (x :: ·)).getD [] = _
    rw [h.lexical]
    rfl
  constructor
  · rw [visible]
    change c.members.map (x :: ·) = _
    rw [h.lexical]
    rfl
  · intro node
    rw [visible]
    by_cases same : node.occurrence.name = x
    · simp [supplied,same]
    · simpa only [supplied,List.mem_cons,Convention.under,ite_eq_right same,or_iff_right same]
        using h.visible node

def entry (locals : List String) (x : String) : Ports → Option (List Pattern × Ports)
  | [] => none
  | (name,args) :: later =>
    if name = x then some (supplied locals x args,later) else none

mutual
def expand (locals : List String) : Pattern → Ports → Option (Pattern × Ports)
  | .bvar i,z => some (.bvar i,z)
  | .fvar x,z => do
    let (args,rest) ← entry locals x z
    return (applyAt x args,rest)
  | .apply op xs,z => do
    let (values,rest) ← expandList locals xs z
    return (.apply op values,rest)
  | .lambda hint body,z => do
    let (t,rest) ← expand locals body z
    return (.lambda hint t,rest)
  | .multiLambda n hints body,z => do
    let (t,rest) ← expand locals body z
    return (.multiLambda n hints t,rest)
  | .subst body value,z => do
    let (t,middle) ← expand locals body z
    let (v,rest) ← expand locals value middle
    return (.subst t v,rest)
  | .collection k xs tail,z => do
    let (values,middle) ← expandList locals xs z
    match tail with
    | none => return (.collection k values none,middle)
    | some x =>
      let (_,rest) ← entry locals x middle
      return (.collection k values (some x),rest)
termination_by structural p _ => p

def expandList (locals : List String) : List Pattern → Ports → Option (List Pattern × Ports)
  | [],z => some ([],z)
  | p :: ps,z => do
    let (v,middle) ← expand locals p z
    let (vs,rest) ← expandList locals ps middle
    return (v :: vs,rest)
termination_by structural ps _ => ps
end

theorem split_read {A B : Type} {m : Read A} {k : A → Read B} {start final : Uses} {out : B}
    (ok : (m >>= k).run start = .ok (out,final)) :
    ∃ a mid, m.run start = .ok (a,mid) ∧ (k a).run mid = .ok (out,final) := by
  rw [StateT.run_bind] at ok
  cases h : m.run start with
  | error msg => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨a,mid⟩ := pair
    rw [h] at ok
    exact ⟨a,mid,rfl,ok⟩

theorem returned {A : Type} {v out : A} {start final : Uses}
    (ok : (pure v : Read A).run start = .ok (out,final)) : v = out :=
  congrArg Prod.fst (Except.ok.inj ok)

theorem read_entry {x : String} {path : List Nat} {tail : Bool} {args : List Pattern}
    {start final : Uses}
    (ok : (DeclaredApplications.use r b locals site path x tail).run start = .ok (args,final)) :
    supplied locals x (arguments? r b x site path) = args := by
  unfold DeclaredApplications.use at ok
  by_cases localUse : x ∈ locals
  · rw [ite_eq_left localUse] at ok
    simp only [supplied,ite_eq_left localUse]
    exact congrArg Prod.fst (Except.ok.inj ok)
  · rw [ite_eq_right localUse] at ok
    simp only [supplied,ite_eq_right localUse]
    cases ds : dependencies? b x with
    | none =>
      simp only [ds,Option.isNone_none,ite_true] at ok
      rw [show arguments? r b x site path = none by simp [arguments?,ds]]
      split at ok <;> exact congrArg Prod.fst (Except.ok.inj ok)
    | some ts =>
      simp only [ds,Option.isNone_some,reduceCtorEq,ite_false] at ok
      cases h : arguments? r b x site path with
      | none => rw [h] at ok; contradiction
      | some ys =>
        rw [h] at ok
        exact congrArg Prod.fst (Except.ok.inj ok)

theorem entered (h : InScope r b c locals) {x : String} {path : List Nat} {tail : Bool}
    {args : List Pattern} {start final : Uses}
    (ok : (DeclaredApplications.use r b locals site path x tail).run start = .ok (args,final))
    (depth : Nat) (k : Option CollType) (later : Ports) :
    let node : CaptureBindingSpec.SpineOccurrence :=
      ⟨⟨x,site,path,CaptureBindingSpec.captureSpine (c.dependencies x).length depth⟩,depth,k⟩
    entry c.locals x ((x,c.actual node) :: later) = some (args,later) := by
  intro node
  simp only [entry,ite_true]
  exact congrArg (fun a => some (a,later)) ((h.visible node).trans (read_entry ok))

mutual
theorem expand_term (h : InScope r b c locals) :
    ∀ {path p start out final},
      (DeclaredApplications.term r b locals site path p).run start = .ok (out,final) →
      ∀ depth later,
        expand c.locals p (applications c.actual
          (spineOccurrences (fun x => (c.dependencies x).length) site path depth p) ++ later) =
            some (out,later)
  | _,.bvar _,_,_,_,ok,_,_ => by
    obtain rfl := returned ok
    rfl
  | _,.fvar x,_,_,_,ok,d,later => by
    rw [DeclaredApplications.term] at ok
    obtain ⟨args,_,read,result⟩ := split_read ok
    obtain rfl := returned result
    rw [expand]
    simp only [applications,spineOccurrences,List.map_cons,List.map_nil,List.cons_append,List.nil_append]
    rw [entered h read d none later]
    rfl
  | _,.apply label xs,_,_,_,ok,d,later => by
    rw [DeclaredApplications.term] at ok
    obtain ⟨ys,_,read,result⟩ := split_read ok
    obtain rfl := returned result
    rw [expand,spineOccurrences,expand_terms h read d later]
    rfl
  | _,.lambda name p,_,_,_,ok,d,later => by
    rw [DeclaredApplications.term] at ok
    obtain ⟨body,_,read,result⟩ := split_read ok
    obtain rfl := returned result
    rw [expand,spineOccurrences,expand_term h read (d+1) later]
    rfl
  | _,.multiLambda n names p,_,_,_,ok,d,later => by
    rw [DeclaredApplications.term] at ok
    obtain ⟨body,_,read,result⟩ := split_read ok
    obtain rfl := returned result
    rw [expand,spineOccurrences,expand_term h read (d+n) later]
    rfl
  | _,.subst p v,_,_,_,ok,d,later => by
    rw [DeclaredApplications.term] at ok
    obtain ⟨body,_,first,result⟩ := split_read ok
    obtain ⟨arg,_,second,result⟩ := split_read result
    obtain rfl := returned result
    rw [expand,spineOccurrences,applications_append,List.append_assoc,
      expand_term h first (d+1)]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [expand_term h second d later]
    rfl
  | _,.collection k xs none,_,_,_,ok,d,later => by
    rw [DeclaredApplications.term] at ok
    obtain ⟨ys,_,read,result⟩ := split_read ok
    change Except.ok (Pattern.collection k ys none,_) = _ at result
    cases result
    rw [expand,spineOccurrences,Option.toList_none,List.map_nil,List.append_nil,expand_terms h read d later]
    rfl
  | _,.collection k xs (some x),_,_,_,ok,d,later => by
    rw [DeclaredApplications.term] at ok
    obtain ⟨ys,_,read,result⟩ := split_read ok
    obtain ⟨args,_,got,result⟩ := split_read result
    obtain rfl := returned result
    rw [expand,spineOccurrences,applications_append,List.append_assoc,expand_terms h read d]
    simp only [Option.bind_eq_bind,Option.bind_some,Option.toList_some,applications,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append]
    rw [entered h got d (some k) later]
    rfl
termination_by structural _ p _ _ _ _ _ _ => p

theorem expand_terms (h : InScope r b c locals) :
    ∀ {path i ps start out final},
      (DeclaredApplications.terms r b locals site path i ps).run start = .ok (out,final) →
      ∀ depth later,
        expandList c.locals ps (applications c.actual
          (spineOccurrencesList (fun x => (c.dependencies x).length) site path depth i ps) ++ later) =
            some (out,later)
  | _,_,[],_,_,_,ok,_,_ => by
    obtain rfl := returned ok
    rfl
  | _,_,x :: xs,_,_,_,ok,d,later => by
    rw [DeclaredApplications.terms] at ok
    obtain ⟨head,_,first,result⟩ := split_read ok
    obtain ⟨tail,_,second,result⟩ := split_read result
    obtain rfl := returned result
    rw [expandList,spineOccurrencesList,applications_append,List.append_assoc,
      expand_term h first d]
    simp only [Option.bind_eq_bind,Option.bind_some]
    rw [expand_terms h second d later]
    rfl
termination_by structural _ _ ps _ _ _ _ _ _ => ps
end

def read {δ Γ p s} (x : Reading l c δ Γ site p s) : Option Pattern := do
  let term ← project x.body
  let (out,[]) ← expand c.locals term (visits c.locals x.body) | none
  return out

theorem read_term (h : InScope r b c locals) {δ Γ p s start out final} (x : Reading l c δ Γ site p s)
    (ok : (DeclaredApplications.term r b locals site [] p).run start = .ok (out,final)) :
    read x = some out := by
  have done := expand_term h ok Γ.length []
  rw [List.append_nil] at done
  unfold read
  rw [x.source,x.arguments]
  change ((expand c.locals p _).bind _) = _
  rw [Convention.nodes,done]
  rfl

end Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationReadback
