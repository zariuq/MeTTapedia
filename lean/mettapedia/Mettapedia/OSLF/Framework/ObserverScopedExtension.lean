module

public import Mettapedia.OSLF.Framework.ObserverReconstruction

/-!
# Binding and multiset instruments in a LanguageDef.Source

A projection of an abstraction returns a value of an adjoined abstraction
sort, keeping the lambda intact. Its application instrument takes an
argument of the declared input sort and returns the instantiated body.
A separate multiset instrument peels one member, giving that member and
the entire remaining multiset together. Its domain names the element sort.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

/-- An opening site for one simple arrow binder. -/
structure Site where
  constructor : String
  arity : ℕ
  index : ℕ
  binder : Option String
  body : String
  domain : String
  codomain : String
  deriving DecidableEq

def siteAt (r : GrammarRule) (i : Fin r.params.length) : Option Site :=
  match r.params.get i with
  | .abstractionNamed name body (.arrow (.base source) (.base target)) =>
      some ⟨r.label,r.params.length,i.val,name,body,source,target⟩
  | .abstractionNamed name body (.base sort) =>
      some ⟨r.label,r.params.length,i.val,name,body,sort,sort⟩
  | _ => none

def sites (lang : LanguageDef.Source) (opened : List String) : List Site :=
  (openedRules lang opened).flatMap fun r =>
    (List.finRange r.params.length).filterMap (siteAt r)

theorem site_iff (lang : LanguageDef.Source) (opened : List String) (s : Site) :
    s ∈ sites lang opened ↔
      ∃ r ∈ openedRules lang opened, ∃ i, siteAt r i = some s := by
  simp only [sites, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]

theorem site_declared {lang : LanguageDef.Source} {opened : List String} {s : Site}
    (member : s ∈ sites lang opened) :
    s.index < s.arity ∧
      ∃ r ∈ openedRules lang opened, r.label = s.constructor ∧ r.params.length = s.arity ∧
        (r.params[s.index]? = some (.abstractionNamed s.binder s.body
          (.arrow (.base s.domain) (.base s.codomain))) ∨
         (s.domain = s.codomain ∧
           r.params[s.index]? = some (.abstractionNamed s.binder s.body (.base s.domain)))) := by
  obtain ⟨r, hr, i, h⟩ := (site_iff _ _ _).mp member
  unfold siteAt at h
  split at h
  · rename_i name body source target e
    cases h
    exact ⟨i.isLt, r, hr, rfl, rfl, Or.inl
      ((List.getElem?_eq_getElem i.isLt).trans (congrArg some e))⟩
  · rename_i name body sort e
    cases h
    exact ⟨i.isLt, r, hr, rfl, rfl, Or.inr
      ⟨rfl,(List.getElem?_eq_getElem i.isLt).trans (congrArg some e)⟩⟩
  · cases h

namespace Site

def tag (s : Site) := s.constructor ++ "," ++ toString s.index

def sort (s : Site) := "Abs⟨" ++ s.tag ++ "⟩"
def pack (s : Site) := "Pack⟨" ++ s.tag ++ "⟩"
def use (s : Site) := "Use⟨" ++ s.tag ++ "⟩"
def take (s : Site) := getLabel s.constructor s.index

def projector (s : Site) : GrammarRule :=
  { label := s.take, category := s.sort,
     params := [.simple "bundle" (.base (answerSort s.constructor))],
     syntaxPattern := [.terminal s.take] }

def packaging (s : Site) : GrammarRule :=
  { label := s.pack, category := s.sort,
     params := [.abstractionNamed s.binder s.body (.arrow (.base s.domain) (.base s.codomain))],
     syntaxPattern := [.terminal s.pack] }

def applicator (s : Site) : GrammarRule :=
  { label := s.use, category := s.codomain,
     params := [.simple "abstraction" (.base s.sort), .simple "argument" (.base s.domain)],
     syntaxPattern := [.terminal s.use] }

def declarations (s : Site) : List GrammarRule := [s.projector,s.packaging,s.applicator]

def store (s : Site) (abstraction : Pattern) := Pattern.apply s.pack [abstraction]

def project (s : Site) (arguments : List Pattern) :=
  Pattern.apply s.take [.apply (argsLabel s.constructor) arguments]

def invoke (s : Site) (stored argument : Pattern) :=
  Pattern.apply s.use [stored,argument]

def projection (s : Site) : RewriteRule :=
  let read := projectionRule s.constructor s.arity s.index
  { read with right := s.store read.right }

def application (s : Site) : RewriteRule where
  name := "instantiate-" ++ s.tag
  typeContext := [("body", .base s.codomain), ("argument", .base s.domain)]
  premises := []
  left := s.invoke (s.store (.lambda s.binder (.fvar "body"))) (.fvar "argument")
  right := .subst (.fvar "body") (.fvar "argument")

def rules (s : Site) := [s.projection,s.application]

end Site

namespace Bag

def select (sort : String) := "Peel⟨" ++ sort ++ "⟩"
def split (sort : String) := "Cut⟨" ++ sort ++ "⟩"
def pairSort (sort : String) := "Split⟨" ++ sort ++ "⟩"

def selector (sort : String) : GrammarRule :=
  { label := select sort, category := pairSort sort,
     params := [.simple "bag" (.collection .hashBag (.base sort))],
     syntaxPattern := [.terminal (select sort)], collectionRepresentation := .wrapped }

def pairing (sort : String) : GrammarRule :=
  { label := split sort, category := pairSort sort,
     params := [.simple "item" (.base sort), .simple "rest" (.collection .hashBag (.base sort))],
     syntaxPattern := [.terminal (split sort)] }

def declarations (sort : String) : List GrammarRule := [selector sort,pairing sort]

def request (sort : String) (items : List Pattern) :=
  Pattern.apply (select sort) [.collection .hashBag items none]

def reply (sort : String) (item : Pattern) (rest : List Pattern) :=
  Pattern.apply (split sort) [item,.collection .hashBag rest none]

def rule (sort : String) : RewriteRule where
  name := "peel-" ++ sort
  typeContext := [("item", .base sort), ("rest", .collection .hashBag (.base sort))]
  premises := []
  left := .apply (select sort) [.collection .hashBag [.fvar "item"] (some "rest")]
  right := .apply (split sort) [.fvar "item",.fvar "rest"]

end Bag

/-- Adjoin the instruments to the same constructor extension that issues
the opening requests. Original rule and declaration order is retained. -/
def extend (lang : LanguageDef.Source) (cut : CollType) (opened bags : List String) : LanguageDef.Source :=
  let prior := observerExtension lang cut opened
  let fields := sites lang opened
  { prior with
    name := prior.name ++ "+Scoped"
    types := prior.types ++ fields.map (fun s => TypeDecl.plain s.sort) ++
      bags.map (fun s => TypeDecl.plain (Bag.pairSort s))
    terms := prior.terms ++ fields.flatMap Site.declarations ++ bags.flatMap Bag.declarations
    rewrites := prior.rewrites ++ fields.flatMap Site.rules ++ bags.map Bag.rule }

theorem binder_rules {lang : LanguageDef.Source} {cut : CollType} {opened bags : List String}
    {s : Site} (h : s ∈ sites lang opened) :
    s.projection ∈ (extend lang cut opened bags).rewrites ∧
    s.application ∈ (extend lang cut opened bags).rewrites := by
  exact ⟨List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s,h,.head _⟩)), List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨s,h,.tail _ (.head _)⟩))⟩

theorem bag_rule {lang : LanguageDef.Source} {cut : CollType} {opened bags : List String}
    {sort : String} (h : sort ∈ bags) :
    Bag.rule sort ∈ (extend lang cut opened bags).rewrites :=
  List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩)

/-- The syntactic head check includes a bare variable, which can answer
any request. The test scans the actual rewrite list including old rules. -/
def potential (label : String) (r : RewriteRule) : Bool :=
  match r.left with
  | .fvar _ => true
  | .apply op _ => op == label
  | _ => false

def Isolated (lang : LanguageDef.Source) (label : String) (r : RewriteRule) :=
  lang.rewrites.filter (potential label) = [r]

theorem potential_of_match {r : RewriteRule} {label : String} {args : List Pattern}
    {b : Bindings} (h : b ∈ matchPattern r.left (.apply label args)) :
    potential label r = true := by
  have rel := matchPattern_iff_matchRel.mp h
  unfold potential
  generalize r.left = p at rel ⊢
  cases rel <;> simp

theorem isolated_iff {base : BasePremiseEvaluator} {lang : LanguageDef.Source}
    {label : String} {r : RewriteRule} (head : Isolated lang label r) (plain : r.premises = [])
    (args : List Pattern) (y : Pattern) :
    Step base lang (.apply label args) y ↔
      ∃ b ∈ matchPattern r.left (.apply label args), applyRuleBindings r b = y := by
  constructor
  · intro step
    obtain ⟨t, ht, b, hm, k, bs, premises, done⟩ := match_of_step step
    rw [matchPatternForRule_eq_syntactic] at hm
    have e : t ∈ lang.rewrites.filter (potential label) :=
      List.mem_filter.mpr ⟨ht,potential_of_match hm⟩
    rw [head, List.mem_singleton] at e
    subst t
    rw [plain] at premises
    have same := premisesAt_nil_eq premises
    subst bs
    rw [applyBindingsForRule, applyBindingsForRuleUsing_empty] at done
    exact ⟨b,hm,done⟩
  · rintro ⟨b,hm,rfl⟩
    have hr : r ∈ lang.rewrites.filter (potential label) := head.symm ▸ List.mem_singleton_self _
    have step := step_of_premiseFree_match (base := base) (List.mem_filter.mp hr).1 plain
      (source := .apply label args) (bindings := b)
      (by rw [matchPatternForRule_eq_syntactic]; exact hm)
    rwa [applyBindingsForRule, applyBindingsForRuleUsing_empty] at step

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

