import Mettapedia.GSLT.Compilation.EvaluationConstructorEquality
import Mettapedia.GSLT.Compilation.EvaluationSymbolicTransfer
import Mettapedia.GSLT.Compilation.DeterministicSegments

/-! # The constructor comparison on an emitted CEK rule table

The checker asks for a forced symbolic transfer at each pair of constructor
heads of each compared sort. The open fields and both continuations can be
instantiated independently at every later use.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ConstructorEquality.Wire
open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Control (Shape TermView)
open EvaluationStructuralValues (NativeTable.Table)
open SymbolicTransfer (Certified)

private def ordinarySort : TermParam → Option String
  | .simple _ (.base s) => some s
  | _ => none

def declarations (l : LanguageDef) : List (String × (String × List String)) :=
  l.terms.filterMap fun g => do return (g.label,g.category,← g.params.mapM ordinarySort)

def signature (l : LanguageDef) : Signature := fun h => ((declarations l).find? fun e => e.1 == h).map Prod.snd

def empty := Pattern.apply "CekEqualityEnd" []
def pair (s : String) (x y rest : Pattern) := Pattern.apply ("CekEqualityPair_" ++ s) [x,y,rest]
def encode (w : Work) (tail : Pattern := empty) := w.foldr (fun p rest => pair p.sort p.left p.right rest) tail
def question (work yes no : Pattern) := Pattern.apply "CekCompare" [work,yes,no]
def landing (yes no : Pattern) : Next → Pattern
  | .finish b => if b then yes else no
  | .more w => question (encode w) yes no

private theorem subst_app (b : Bindings) (h : String) (xs : List Pattern) :
    applyBindings b (.apply h xs) = .apply h (xs.map (applyBindings b)) := by rw [applyBindings.eq_def]

private theorem subst_fields (b : Bindings) (ss : List String) (xs ys : List Pattern) (tail : Pattern) :
    applyBindings b (encode (fields ss xs ys) tail) =
      encode (fields ss (xs.map (applyBindings b)) (ys.map (applyBindings b))) (applyBindings b tail) := by
  induction ss generalizing xs ys with
  | nil => rfl
  | cons s ss ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases ys with
      | nil => rfl
      | cons y ys =>
        change applyBindings b (pair s x y (encode (fields ss xs ys) tail)) = _
        change applyBindings b (.apply _ [x,y,encode (fields ss xs ys) tail]) =
          .apply _ [applyBindings b x,applyBindings b y,encode (fields ss (xs.map _) (ys.map _)) (applyBindings b tail)]
        rw [subst_app]; simp only [List.map_cons,List.map_nil,ih xs ys]

private theorem encode_append (a b : Work) : encode (a++b) = encode a (encode b) := by
  simp [encode]

inductive Case where
  | finish
  | heads (s c d : String) (leftSorts rightSorts : List String)
  deriving DecidableEq, Repr

private def vars (prefix_ : String) (n : Nat) := (List.range n).map (fun i => Pattern.fvar (prefix_ ++ toString i))
private abbrev yv := Pattern.fvar "yes"
private abbrev nv := Pattern.fvar "no"
private abbrev rv := Pattern.fvar "rest"
def Case.args : Case → List Pattern
  | .finish => [empty,yv,nv]
  | .heads s c d ss ts => [pair s (.apply c (vars "left" ss.length)) (.apply d (vars "right" ts.length)) rv,yv,nv]
def Case.result : Case → Pattern
  | .finish => yv
  | .heads _ c d ss ts =>
    if c == d then question (encode (fields ss (vars "left" ss.length) (vars "right" ts.length)) rv) yv nv else nv

private abbrev Check (l : LanguageDef) (d : Case) := Certified l "CekCompare" d.args d.result
private def fieldContext (prefix_ : String) (ss : List String) : List (String × TypeExpr) :=
  ss.zipIdx.map fun (s,i) => (prefix_ ++ toString i,.base s)

def Case.context : Case → List (String × TypeExpr)
  | .finish => [("yes",.base "CekState"),("no",.base "CekState")]
  | .heads _ _ _ ss ts => fieldContext "left" ss ++ fieldContext "right" ts ++
      [("rest",.base "CekEqualityWork"),("yes",.base "CekState"),("no",.base "CekState")]

private def checkCase (l : LanguageDef) (d : Case) : Option (Check l d) := do
  let cert ← SymbolicTransfer.check l "CekCompare" d.args d.result
  guard (cert.row.typeContext.Perm d.context)
  return cert

private theorem vars_shapes (prefix_ : String) (n : Nat) :
    LinearRootPatterns.shapes (vars prefix_ n) = some (Shape.holes n) := by
  have each (is_ : List Nat) : LinearRootPatterns.shapes (is_.map (fun i => .fvar (prefix_ ++ toString i))) =
      some (Shape.holes is_.length) := by
    induction is_ with
    | nil => rfl
    | cons i is_ ih =>
      simp only [List.map_cons,LinearRootPatterns.shapes,LinearRootPatterns.shape,ih]
      rfl
  simpa [vars] using each (List.range n)

private def shell : Case → Shape String
  | .finish => .con "CekCompare" [.con "CekEqualityEnd" [],.hole,.hole]
  | .heads s c d ss ts => .con "CekCompare" [.con ("CekEqualityPair_" ++ s)
      [.con c (Shape.holes ss.length),.con d (Shape.holes ts.length),.hole],.hole,.hole]

private theorem caseMask {l d} (cert : Check l d) : cert.mask = shell d := by
  have read := cert.inputShape
  rw [cert.original] at read
  cases d <;> simpa [Case.args,shell,empty,pair,LinearRootPatterns.shape,LinearRootPatterns.shapes,vars_shapes,pure] using read.symm

private theorem end_step {l} (cert : Check l .finish) (rel : Engine.RelationEnv) (yes no t : Pattern) :
    Step rel l (question empty yes no) t ↔ t = yes := by
  have fit : LinearRootPatterns.fits cert.mask (question empty yes no) = true := by rw [caseMask]; rfl
  obtain ⟨env,eq⟩ := cert.realize _ fit
  have fieldsEq := eq
  simp only [Case.args,question,empty,subst_app,List.map_cons,List.map_nil,Pattern.apply.injEq,
    List.cons.injEq,true_and,and_true] at fieldsEq
  simpa only [eq,Case.result,fieldsEq.1] using cert.step_iff env rel t

private theorem pair_step {l s c d ss ts} (cert : Check l (.heads s c d ss ts)) (rel : Engine.RelationEnv)
    (xs ys : List Pattern) (left : xs.length = ss.length) (right : ys.length = ts.length)
    (tail yes no t : Pattern) :
    Step rel l (question (pair s (.apply c xs) (.apply d ys) tail) yes no) t ↔
      t = if c == d then question (encode (fields ss xs ys) tail) yes no else no := by
  have fit : LinearRootPatterns.fits cert.mask (question (pair s (.apply c xs) (.apply d ys) tail) yes no) = true := by
    rw [caseMask]
    have a : Shape.fitsArgs (V := TermView.ofPattern) (Shape.holes ss.length) xs = true :=
      (Shape.fitsArgs_holes (V := TermView.ofPattern)).trans (decide_eq_true left)
    have b : Shape.fitsArgs (V := TermView.ofPattern) (Shape.holes ts.length) ys = true :=
      (Shape.fitsArgs_holes (V := TermView.ofPattern)).trans (decide_eq_true right)
    simp [shell,question,pair,LinearRootPatterns.fits,Shape.fits,Shape.fitsArgs,TermView.ofPattern,a,b]
  obtain ⟨env,eq⟩ := cert.realize _ fit
  have fieldsEq := eq
  simp only [Case.args,question,pair,subst_app,List.map_cons,List.map_nil,Pattern.apply.injEq,
    List.cons.injEq,true_and,and_true] at fieldsEq
  have physical := cert.step_iff env rel t
  rw [eq] at physical
  rw [physical]
  apply Iff.of_eq
  congr 1
  cases same : c == d <;> simp [Case.result,same,question,subst_app,subst_fields,fieldsEq]

private def constructors (l : LanguageDef) (s : String) :=
  (declarations l).filter (fun entry => entry.2.1 == s)

def casesFor (l : LanguageDef) (sorts : List String) : List Case := .finish :: sorts.flatMap fun s =>
  (constructors l s).flatMap fun (c,_,ss) => (constructors l s).map fun (d,_,ts) => .heads s c d ss ts

structure Installed (source target : LanguageDef) (sorts : List String) : Type where
  checked : (casesFor source sorts).all (fun op => (checkCase target op).isSome) = true
  privateNames : ∀ r ∈ target.rewrites.filter (Control.LocalStrategy.candidateAt "CekCompare"),
    r.name ∉ source.rewrites.map RewriteRule.name
  closed : ∀ s ∈ sorts, ∀ h ∈ constructors source s, h.2.2 ⊆ sorts

def install (source target : LanguageDef) (sorts : List String) : Option (Installed source target sorts) :=
  if ok : (casesFor source sorts).all (fun op => (checkCase target op).isSome) = true ∧
      (∀ r ∈ target.rewrites.filter (Control.LocalStrategy.candidateAt "CekCompare"), r.name ∉ source.rewrites.map RewriteRule.name) ∧
      ∀ s ∈ sorts, ∀ h ∈ constructors source s, h.2.2 ⊆ sorts then some ⟨ok.1,ok.2.1,ok.2.2⟩ else none

private def Installed.row {l target sorts} (inst : Installed l target sorts) {op} (member : op ∈ casesFor l sorts) :
    Check target op := (checkCase target op).get (List.all_eq_true.mp inst.checked op member)

private theorem known {l : LanguageDef} {s h ss} (decl : signature l h = some (s,ss)) :
    (h,s,ss) ∈ constructors l s := by
  obtain ⟨⟨label,sort,ss'⟩,found,eq⟩ := Option.map_eq_some_iff.mp decl
  have name := List.find?_some found
  change (label == h) = true at name
  obtain rfl := beq_iff_eq.mp name
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found,by simp⟩

private theorem ordinary_fields (ps : List TermParam) (ss : List String) (read : ps.mapM ordinarySort = some ss) :
    ps.all (fun p => match p with | .simple _ (.base _) => true | _ => false) = true ∧
    ps.map (fun p => match p.typeExpr with | .base s => s | _ => "") = ss := by
  induction ps generalizing ss with
  | nil => cases read; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    rw [List.mapM_cons] at read
    obtain ⟨s,a,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rest,b,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨fields,sorts⟩ := ih _ b
    cases p <;> try contradiction
    rename_i x ty
    cases ty <;> try contradiction
    cases a
    exact ⟨fields,congrArg (_ :: ·) sorts⟩

private theorem agrees_with_partition {l h s ss} (unique : (l.terms.map GrammarRule.label).Nodup)
    (decl : signature l h = some (s,ss)) :
    h ∈ (NativeRootFallback.signature l).constructors s ∧ (NativeRootFallback.signature l).arguments h = ss := by
  have within := (List.mem_filter.mp (known decl)).1
  obtain ⟨g,member,built⟩ := List.mem_filterMap.mp within
  obtain ⟨sorts,read,e⟩ := Option.bind_eq_some_iff.mp built
  cases e
  obtain ⟨fields,same⟩ := ordinary_fields g.params _ read
  have found : l.terms.find? (fun row => row.label == g.label) = some g := by
    cases q : l.terms.find? (fun row => row.label == g.label) with
    | none => exact (List.find?_eq_none.mp q _ member (by simp)).elim
    | some row =>
      have label : row.label = g.label := eq_of_beq (List.find?_some (p := fun v : GrammarRule => v.label == g.label) q)
      rw [List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some q) member label]
  constructor
  · simp only [NativeRootFallback.signature,List.mem_eraseDups,List.mem_map]
    exact ⟨g,List.mem_filter.mpr ⟨member,Bool.and_eq_true_iff.mpr ⟨by simp,fields⟩⟩,rfl⟩
  · simp [NativeRootFallback.signature,found]; exact same

mutual
theorem conforming {l s t} (unique : (l.terms.map GrammarRule.label).Nodup) (typed : Object (signature l) s t) :
    Control.Conforms (NativeRootFallback.signature l) s t := by
  cases typed with
  | @app h s ss xs decl children =>
    obtain ⟨known_,args⟩ := agrees_with_partition unique decl
    exact .mk rfl known_ (args ▸ conformingArgs unique children)
theorem conformingArgs {l ss xs} (unique : (l.terms.map GrammarRule.label).Nodup) (typed : Objects (signature l) ss xs) :
    Control.ConformsArgs (NativeRootFallback.signature l) ss xs := by
  cases typed with
  | nil => exact .nil
  | cons a b => exact .cons (conforming unique a) (conformingArgs unique b)
end

private theorem listed {l sorts s c d ss ts} (inside : s ∈ sorts)
    (a : signature l c = some (s,ss)) (b : signature l d = some (s,ts)) : Case.heads s c d ss ts ∈ casesFor l sorts :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨s,inside,List.mem_flatMap.mpr
    ⟨(c,s,ss),known a,List.mem_map.mpr ⟨(d,s,ts),known b,rfl⟩⟩⟩)

def Supported (sorts : List String) (w : Work) := ∀ p ∈ w, p.sort ∈ sorts

private theorem fieldSorts {ss : List String} {xs ys} {p} (member : p ∈ fields ss xs ys) : p.sort ∈ ss := by
  induction ss generalizing xs ys with
  | nil => contradiction
  | cons s ss ih =>
    cases xs <;> cases ys <;> simp only [fields,List.not_mem_nil,List.mem_cons] at member
    rcases member with rfl | later
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih later)

theorem Installed.one {source target sorts} (inst : Installed source target sorts)
    (w : Work) (well : Well (signature source) w) (supported : Supported sorts w)
    (rel : Engine.RelationEnv) (yes no t : Pattern) :
    ∃ move, step (signature source) w = some move ∧
      (Step rel target (question (encode w) yes no) t ↔ t = landing yes no move) ∧
      (∀ next, move = .more next → Supported sorts next) := by
  cases w with
  | nil => exact ⟨_,rfl,end_step (inst.row List.mem_cons_self) rel yes no t,by intros; contradiction⟩
  | cons p tail =>
    have ⟨a,b⟩ := well p List.mem_cons_self
    have inside := supported p List.mem_cons_self
    obtain ⟨s,x,y⟩ := p
    cases a with
    | @app c _ ss xs decl typed =>
      cases b with
      | @app d _ ts ys other typed' =>
        have physical := pair_step (inst.row (listed inside decl other)) rel xs ys typed.length typed'.length (encode tail) yes no t
        by_cases same : c = d
        · subst d
          obtain rfl : ts = ss := (Prod.mk.inj (Option.some.inj (other.symm.trans decl))).2
          refine ⟨.more (fields ts xs ys ++ tail),?_,?_,?_⟩
          · simp [step,decl,typed.length,typed'.length,pure]
          · simpa only [encode,List.foldr_cons,landing,List.foldr_append,beq_self_eq_true,ite_true] using physical
          · rintro next eq
            cases eq
            intro e member
            rcases List.mem_append.mp member with child | later
            · exact inst.closed s inside (c,s,_) (known decl) (fieldSorts child)
            · exact supported e (List.mem_cons_of_mem _ later)
        · exact ⟨.finish false,by simp [step,decl,other,typed.length,typed'.length,same,pure],
            by simpa [encode,landing,same] using physical,by intros; contradiction⟩

theorem Installed.quiet {source target sorts} (inst : Installed source target sorts) (work yes no : Pattern) :
    SymbolicTransfer.guestEnabled source target (question work yes no) = false := by
  apply SymbolicTransfer.quiet_of_matched
  intro r member b matched
  exact inst.privateNames r (List.mem_filter.mpr ⟨member,EvaluationLocalWords.ValueRoots.matched_candidate matched⟩)

/-- Real read-back of a comparison: every execution is forced through a
positive number of ordinary reference steps to the selected continuation.
The term and stack held by either continuation are arbitrary. -/
theorem Installed.settles {source target sorts} (inst : Installed source target sorts) (rel : Engine.RelationEnv)
    (w : Work) (well : Well (signature source) w) (supported : Supported sorts w) (yes no : Pattern) :
    ∃ k, 0 < k ∧ k ≤ weight w + 1 ∧ DeterministicSegments.Interval (Step rel target) (SymbolicTransfer.guestEnabled source target) k
      (question (encode w) yes no) (if agrees w then yes else no) := by
  rcases step_spec _ w well with finish | ⟨next,more,typed,smaller,same⟩
  · have forced (t : Pattern) : Step rel target (question (encode w) yes no) t ↔ t = (if agrees w then yes else no) := by
      obtain ⟨move,ran,only,_⟩ := inst.one w well supported rel yes no t
      obtain rfl : move = .finish (agrees w) := Option.some.inj (ran.symm.trans finish)
      exact only
    exact ⟨1,by omega,by omega,.advance (inst.quiet ..) forced (.nil _)⟩
  · have moveData (t : Pattern) : (Step rel target (question (encode w) yes no) t ↔ t = question (encode next) yes no) ∧ Supported sorts next := by
      obtain ⟨move,ran,only,carry⟩ := inst.one w well supported rel yes no t
      obtain rfl : move = .more next := Option.some.inj (ran.symm.trans more)
      exact And.intro only (carry next rfl)
    obtain ⟨k,positive,bound,rest⟩ := inst.settles rel next typed (moveData no).2 yes no
    rw [same] at rest
    exact ⟨k+1,by omega,by omega,.advance (inst.quiet ..) (fun t => (moveData t).1) rest⟩
termination_by weight w
decreasing_by omega


end Mettapedia.GSLT.Compilation.ConstructorEquality.Wire
