module

public import Mettapedia.GSLT.Compilation.ProgramText.Reading
public import Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
public import Mettapedia.GSLT.LanguageDef.EquationSemantics

/-!
# Directed terms and equations exposing them

A `PRewrite` node is the binary constructor `~>`. An authored equation
can give another constructor that same directed reading. It does not
orient the equation, install a transform or change the identifier of an
existing declaration. The self-read is of the actual constructor term in
the space. If the equations give incompatible readings of one atom, no
deterministic reader can realize both.

The source-to-term interpretation of the fields is a parameter. This
lets a language keep its own representation of constructors, literals,
collections and variables. Binding of the outer telescope is shared.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText.Directed

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (Applications bindNames)
open Mettapedia.OSLF.Binding (Term)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Reflection.Acting
open Scoped (sig action Form ScopedRule Canonical description)
open Interface.Frames (Frame)

/-- Read any actual production with two children, preserving all the
binder information supplied by the module's application context. -/
theorem pRewrite (φ : Applications) {tree left right : Atom} {p q : Pattern}
    (node : LbnfDecode.node tree = .ok ("PRewrite",[left,right]))
    (l : LbnfDecode.patternAt φ left = .ok p)
    (r : LbnfDecode.patternAt φ right = .ok q) :
    LbnfDecode.patternAt φ tree = .ok (φ.object "~>" [p,q]) := by
  have children : LbnfDecode.subterms tree =
      .ok ("PRewrite",[⟨left,LbnfDecode.node_smaller node left (by simp)⟩,
        ⟨right,LbnfDecode.node_smaller node right (by simp)⟩]) := by
    unfold LbnfDecode.subterms
    split
    · rename_i h
      rw [node] at h
      cases h
    · rename_i h
      rw [node] at h
      cases h
      rfl
  rw [LbnfDecode.patternAt, children]
  change (do
    let x ← LbnfDecode.patternAt φ left
    let y ← LbnfDecode.patternAt φ right
    pure (φ.object "~>" [x,y])) = _
  rw [l,r]
  rfl

/-- Under ordinary slots this is an application of the declared binary
constructor. In particular it has no stepping effect at parse time. -/
theorem pRewrite_default {tree left right : Atom} {p q : Pattern}
    (node : LbnfDecode.node tree = .ok ("PRewrite",[left,right]))
    (l : LbnfDecode.pattern left = .ok p) (r : LbnfDecode.pattern right = .ok q) :
    LbnfDecode.pattern tree = .ok (.apply "~>" [p,q]) :=
  pRewrite {} node l r

/-- Endpoints are supplied after the source's binding read. -/
abbrev Display := Pattern → Option Form

def nest : Nat → Form → Form
  | 0, x => x
  | n+1, x => .lam (nest n x)

/-- A declaration at the root, with any telescope surrounding both
sides of the rewrite. Other positions are data. -/
def directed (showTerm : Display) : Pattern → Option Form
  | .lambda _ inner => (directed showTerm inner).map .lam
  | .multiLambda n _ inner => (directed showTerm inner).map (nest n)
  | .apply "~>" [p,q] => do return .list [.sym "~>",← showTerm p,← showTerm q]
  | _ => none

def read (showTerm : Display) (p : Pattern) : Option ScopedRule :=
  (directed showTerm (bindNames [] p)).bind Scoped.rewrite

theorem rewrite_nest (n : Nat) (x : Form) :
    Scoped.rewrite (nest n x) = Scoped.rewrite x := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

def slots (x y : Form) :=
  Scoped.slots [.list [.sym "take",Scoped.release 0 x],.list [.sym "make",Scoped.release 0 y]]

def replace {s : Scoped.Slots} (x y : Scoped.Field s) : ScopedRule :=
  ⟨Scoped.frame s,⟨[x],[],[],[],[y]⟩,[]⟩

/-- The two sides are opened together, with the same arity for every
local function and no capture beneath the binders in either side. -/
theorem read_sides (n : Nat) (x y : Form) (r : ScopedRule) :
    Scoped.rewrite (nest n (.list [.sym "~>",x,y])) = some r ↔
      ∃ (l v : Scoped.Field (slots x y)),
        Scoped.value (slots x y) (Scoped.release 0 x) = some l ∧
        Scoped.value (slots x y) (Scoped.release 0 y) = some v ∧ r = replace l v := by
  rw [rewrite_nest]
  unfold slots
  simp only [Scoped.rewrite, Scoped.body, List.foldlM_cons, List.foldlM_nil, Scoped.add,
    List.mapM_cons, List.mapM_nil, bind, Option.bind, pure]
  generalize Scoped.value _ (Scoped.release 0 x) = a
  generalize Scoped.value _ (Scoped.release 0 y) = b
  cases a <;> cases b <;> simp [eq_comm, replace, Scoped.Clauses.rule]

/-- At the root, an infix source node produces exactly the same
take/make transform as the prefix notation. -/
theorem source_iff {tree left right : Atom} {p q : Pattern} {showTerm : Display} {x y : Form}
    (node : LbnfDecode.node tree = .ok ("PRewrite",[left,right]))
    (l : LbnfDecode.pattern left = .ok p) (r : LbnfDecode.pattern right = .ok q)
    (first : showTerm (bindNames [] p) = some x) (second : showTerm (bindNames [] q) = some y)
    (rule : ScopedRule) :
    (LbnfDecode.pattern tree).toOption.bind (read showTerm) = some rule ↔
      ∃ l v, Scoped.value (slots x y) (Scoped.release 0 x) = some l ∧
        Scoped.value (slots x y) (Scoped.release 0 y) = some v ∧ rule = replace l v := by
  rw [pRewrite_default node l r]
  change (directed showTerm (.apply "~>" [bindNames [] p,bindNames [] q])).bind Scoped.rewrite = _ ↔ _
  rw [directed,first,second]
  exact read_sides 0 x y rule

/-- The declarations whose equations are exposed as directed readings.
A proof of an equation alone does not insert a new atom in a space. -/
structure Alias (base : BasePremiseEvaluator) (specification : LanguageDef.Source) where
  written : Pattern
  exposed : Pattern
  identifies : EquationEquiv base specification written exposed

variable {base : BasePremiseEvaluator} {specification : LanguageDef.Source}
  (showTerm : Display) (aliases : Set (Alias base specification))

/-- The actual closed atom, still written with its own constructor. -/
def spelling (a : Alias base specification) :=
  (showTerm (bindNames [] a.written)).bind Scoped.closed

/-- Only a closed exposed rewrite supplies a reading. Its local names
are resolved before it is opened as a transform. -/
def exposedRule (a : Alias base specification) : Option ScopedRule :=
  ((directed showTerm (bindNames [] a.exposed)).bind Scoped.closed).bind fun tree =>
    Scoped.rewrite (Scoped.shape tree)

/-- A declaration can have an ordinary reading and several proposed
readings by explicit equations. All must agree, including the mode. -/
def offers (tree : Term sig [] ()) : Set (Mode × ScopedRule) :=
  {u | Scoped.decode tree = some u ∨ ∃ a ∈ aliases,
    spelling showTerm a = some tree ∧ u.1 = .whenever ∧ exposedRule showTerm a = some u.2}

/-- Determinacy is local to this atom. A conflict at one atom does not
change any other reading. -/
def interpretation : Language action where
  reads := {t | ∃ tree mode r, Canonical tree ∧
    (mode,r) ∈ offers showTerm aliases tree ∧ (offers showTerm aliases tree).Subsingleton ∧
    description tree mode r = t}
  unique := by
    rintro _ ⟨x,m,r,cx,h,unique,rfl⟩ _ ⟨y,n,q,cy,k,_,rfl⟩ a eq
    obtain rfl := Scoped.same_tree (a := a) cx cy eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (unique h k)
    rfl

theorem member_iff (tree : Term sig [] ()) (t : Transform action) (a : Frame sig)
    (normal : Canonical tree) :
    t ∈ (interpretation showTerm aliases).reads ∧ action.E (t.atom a) (HigherOrder.atom tree a) ↔
      (offers showTerm aliases tree).Subsingleton ∧
      ∃ m r, (m,r) ∈ offers showTerm aliases tree ∧ t = description tree m r := by
  constructor
  · rintro ⟨⟨other,m,r,co,h,unique,rfl⟩,eq⟩
    obtain rfl := Scoped.same_tree (a := a) co normal eq
    exact ⟨unique,m,r,h,rfl⟩
  · rintro ⟨unique,m,r,h,rfl⟩
    exact ⟨⟨tree,m,r,normal,h,unique,rfl⟩,(action.equivalence _).refl _⟩

/-- Without an equation, the original and extended readers agree. -/
theorem no_aliases :
    (interpretation showTerm (∅ : Set (Alias base specification))).reads = Scoped.language.reads := by
  ext t
  constructor
  · rintro ⟨tree,m,r,normal,h,_,rfl⟩
    rcases h with read | ⟨_,empty,_⟩
    · exact ⟨tree,m,r,normal,read,rfl⟩
    · cases empty
  · rintro ⟨tree,m,r,normal,read,rfl⟩
    refine ⟨tree,m,r,normal,.inl read,?_,rfl⟩
    rintro a (one | ⟨_,empty,_⟩) b (two | ⟨_,empty',_⟩)
    · exact Option.some.inj (one.symm.trans two)
    all_goals contradiction

/-- The extension changes only the interpretation of descriptions.
The ambient program and the step discipline remain those of the reading. -/
def one (input : Scoped.Reading) :=
  Step (O := Nat) (RuleSyntax.Contextual.declarations sig) input.program
    (interpretation showTerm aliases).reads

theorem one_without_equations (input : Scoped.Reading) :
    one showTerm (∅ : Set (Alias base specification)) input = input.one := by
  unfold one
  rw [no_aliases]
  rfl

/-- An unambiguous addition of equations preserves every old step,
including a step of an acting atom that was already present. -/
theorem one_of_previous (unambiguous : ∀ tree, (offers showTerm aliases tree).Subsingleton)
    {input : Scoped.Reading} {s s'} (step : input.one s s') :
    one showTerm aliases input s s' := by
  refine Step.mono (cache := Scoped.language.reads) ?_ step
  rintro _ ⟨tree,m,r,normal,read,rfl⟩
  exact ⟨tree,m,r,normal,.inl read,unambiguous tree,rfl⟩

variable {showTerm aliases} {tree : Term sig [] ()} {a : Alias base specification} {r : ScopedRule}

/-- An equated constructor gets the directed transform, with a read of
its *own* physical spelling. A match for the bare direction alone cannot
supply that read. -/
theorem alias_iff (member : a ∈ aliases) (displayed : spelling showTerm a = some tree)
    (replacement : exposedRule showTerm a = some r) (normal : Canonical tree) :
    description tree .whenever r ∈ (interpretation showTerm aliases).reads ↔
      (offers showTerm aliases tree).Subsingleton := by
  constructor
  · intro licensed
    exact ((member_iff showTerm aliases tree _ (Scoped.frame []) normal).mp
      ⟨licensed,(action.equivalence _).refl _⟩).1
  · intro unique
    exact ⟨tree, .whenever,r,normal,.inr ⟨a,member,displayed,rfl,replacement⟩,unique,rfl⟩

theorem stored_rewrite {s : Scoped.Slots} (l v : Scoped.Field s) (tree : Term sig [] ()) :
    (description tree .whenever (replace l v)).stored.body =
      ⟨[l],[HigherOrder.atom tree (Scoped.frame s)],[],[],[v]⟩ := rfl

/-- Ambiguous equations cannot be resolved by taking the first one. -/
theorem conflict {b : Alias base specification} {q : ScopedRule}
    (first : a ∈ aliases) (second : b ∈ aliases)
    (name : spelling showTerm a = some tree) (same : spelling showTerm b = some tree)
    (one : exposedRule showTerm a = some r) (two : exposedRule showTerm b = some q)
    (different : r ≠ q) :
    ¬ (offers showTerm aliases tree).Subsingleton := by
  intro unique
  have eq := unique (x := (.whenever,r)) (y := (.whenever,q))
    (.inr ⟨a,first,name,rfl,one⟩) (.inr ⟨b,second,same,rfl,two⟩)
  exact different (Prod.mk.inj eq).2

/-- A producer installs a description only by an admitted firing that
actually makes it. This applies to any checking and publication scheme. -/
theorem publishes {L : Language action} (t : Transform action) (known : t ∈ L.reads)
    {O : Type} [DecidableEq O] {P : RuleSyntax.Program (RuleSyntax.Contextual.Terms sig)}
    {s : RuleSyntax.State (RuleSyntax.Contextual.Terms sig) O}
    (f : RuleSyntax.Firing O (RuleSyntax.Contextual.declarations sig) P s.frame)
    (ad : f.Admits action s) {o : O}
    (made : (o,t.atom ((RuleSyntax.Contextual.declarations sig).target f.ext)) ∈
      f.selection.made.zip (f.opened action).produce) :
    t ∈ live L (f.result action s) := by
  refine ⟨known,o,?_,t.literal (f.result_label_made ad.1 made)⟩
  exact Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.mem_fire.mpr
    (.inr (List.mem_toFinset.mpr (List.of_mem_zip made).1))

/-- A failing check prevents the proposed publication even when its
result is a well-formed transform. -/
theorem failed_guard {O : Type} [DecidableEq O] {P : RuleSyntax.Program (RuleSyntax.Contextual.Terms sig)}
    {s : RuleSyntax.State (RuleSyntax.Contextual.Terms sig) O}
    (f : RuleSyntax.Firing O (RuleSyntax.Contextual.declarations sig) P s.frame)
    {b : Frame sig} {σ : Mettapedia.OSLF.Binding.ContextualFamily.Assignment
      ((RuleSyntax.Contextual.declarations sig).target f.ext).arity b.arity}
    (solved : action.Models σ (f.information action s)) {c}
    (guard : c ∈ (f.opened action).checks)
    (failed : ¬ RuleSyntax.checkHolds action σ (f.row action s) s.present c) :
    ¬ f.Admits action s :=
  fun ad => failed ((ad.2.2.2 b σ solved).1 c guard)

/-- The selected atom can expose a persistent replacement only when
the actual terms on both sides have been read. The description being
read is the written constructor and retains its occurrence identity. -/
theorem exposes_iff (shown : spelling showTerm a = some tree)
    (member : a ∈ aliases) (normal : Canonical tree)
    (unique : (offers showTerm aliases tree).Subsingleton)
    {n : Nat} {left right : Form} {exposed : Term sig [] ()}
    (readable : (directed showTerm (bindNames [] a.exposed)).bind Scoped.closed = some exposed)
    (shape : Scoped.shape exposed = nest n (.list [.sym "~>",left,right]))
    {l v : Scoped.Field (slots left right)}
    (hl : Scoped.value (slots left right) (Scoped.release 0 left) = some l)
    (hv : Scoped.value (slots left right) (Scoped.release 0 right) = some v)
    (t : Transform action) (b : Frame sig) :
    t ∈ (interpretation showTerm aliases).reads ∧ action.E (t.atom b) (HigherOrder.atom tree b) ↔
      t = description tree .whenever (replace l v) := by
  have eq : exposedRule showTerm a = some (replace l v) := by
    unfold exposedRule
    rw [readable, Option.bind_some, shape,read_sides]
    exact ⟨l,v,hl,hv,rfl⟩
  have offered : (.whenever,replace l v) ∈ offers showTerm aliases tree :=
    .inr ⟨a,member,shown,rfl,eq⟩
  rw [member_iff _ _ _ _ _ normal]
  constructor
  · rintro ⟨_,m,q,h,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (unique h offered)
    rfl
  · rintro rfl
    exact ⟨unique,_,_,offered,rfl⟩

/-- A concrete equation witness is enough to name an exposure, including
an equation under an arbitrary binding context. -/
def fromEquation {p q : Pattern} (context : Mettapedia.OSLF.MeTTaIL.DerivedContexts.OneHoleContext)
    (visible : EquationInstance base specification p q) : Alias base specification :=
  ⟨context.fill p,context.fill q,equationInstance_fill_equivalent context visible⟩

end Mettapedia.GSLT.Compilation.ProgramText.Directed
