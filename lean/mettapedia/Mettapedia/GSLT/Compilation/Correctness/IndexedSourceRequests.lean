module

public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceContexts
public import Mettapedia.GSLT.Compilation.Correctness.PathConversion

/-!
# Open requests at indexed source rules

An application cites an ordinal in a selected inventory. The same
substitution instantiates its two typed endpoints and every ordered
premise. Replay checks all fields at their dependent types, including
those absent from the conclusion. It checks the caller telescope even
for nullary instances. The substitution theorem supplies both endpoint
typings without a new search at a substituted head.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentFormation.Standard (Evidence)
open ModuleSource.ReplacementOccurrences (asRule)

structure Point (n : Nat) where
  term : Expr n
  type : Expr n
  deriving DecidableEq, Repr

inductive Query (n : Nat) where
  | step (x y : Point n)
  | law (x y : Point n)
  | path (x y : Point n)
  deriving DecidableEq, Repr

variable {n m : Nat}

def observe : Query n → PathPremises.Shape (Point n)
  | .step x y => .step x y
  | .law x y => .equation x y
  | .path x y => .path x y

def Query.left : Query n → Point n
  | .step a _ | .law a _ | .path a _ => a

def Query.right : Query n → Point n
  | .step _ b | .law _ b | .path _ b => b

def Point.Typed (e : Entry) (Γ : Tower.Ctx n) (x : Point n) :=
  FormationSensitive.Judgment e.rules Γ x.term x.type

def Point.verify (e : Entry) (Γ : Tower.Ctx n) (x : Point n) (h : Evidence n) :=
  e.verify Γ x.term x.type h

def Query.Typed (e : Entry) (Γ : Tower.Ctx n) (q : Query n) :=
  q.left.Typed e Γ ∧ q.right.Typed e Γ

def Query.verify (e : Entry) (Γ : Tower.Ctx n) (q : Query n) (h : Evidence n × Evidence n) :=
  q.left.verify e Γ h.1 && q.right.verify e Γ h.2

theorem Query.verify_iff (e : Entry) (Γ : Tower.Ctx n) (q : Query n) :
    (∃ h, q.verify e Γ h) ↔ q.Typed e Γ := by
  simp only [verify,Point.verify,Bool.and_eq_true,Prod.exists,exists_and_left,exists_and_right,
    e.verify_iff,Typed,Point.Typed]

def Query.suggest (e : Entry) (Γ : Tower.Ctx n) (fuel : Nat) (q : Query n) :
    Option (Evidence n × Evidence n) := do
  return (← e.prove fuel Γ q.left.term q.left.type,← e.prove fuel Γ q.right.term q.right.type)

namespace Edge

variable {e : Entry} {Δ : Tower.Ctx m} {k : Kind} (edge : Edge e Δ k)
  (σ : Sub Tower.Head m n)

def left : Point n := ⟨subst σ edge.endpoints.left,subst σ edge.receipt.leftType⟩

def right : Point n := ⟨subst σ edge.endpoints.right,subst σ edge.receipt.rightType⟩

def demand : Query n :=
  match k with
  | .step => .step (edge.left σ) (edge.right σ)
  | .equation => .law (edge.left σ) (edge.right σ)

theorem typed {Γ : Tower.Ctx n} (formed : FormationSensitive.ContextFormation e.rules Γ)
    (args : FormationSensitive.CtxMor e.rules Δ Γ σ) : (edge.demand σ).Typed e Γ := by
  have pair := edge.instantiate formed args
  rw [e.verify_iff,e.verify_iff] at pair
  cases k <;> exact pair

theorem equation {a : Edge e Δ .equation} : (a.left σ).type = (a.right σ).type :=
  congrArg (subst σ) (a.declarations.1 rfl)

end Edge

namespace Program

variable (p : Program)

def sites : (k : Kind) → List (Rule p.entry k p.forms p.fuel)
  | .step => p.rewrites
  | .equation => p.equations

def written : Kind → List Mettapedia.OSLF.MeTTaIL.Syntax.RewriteRule
  | .step => p.entry.language.rewrites
  | .equation => p.entry.language.equations.map asRule

theorem sites_exact (k : Kind) : (p.sites k).map Rule.written = p.written k := by
  cases k
  · exact p.originalSteps
  · exact p.originalLaws

end Program

structure Citation (p : Program) (n : Nat) where
  kind : Kind
  index : Fin (p.sites kind).length
  args : Sub Tower.Head ((p.sites kind).get index).clause.frame.slots.length n

namespace Citation

variable {p : Program} (c : Citation p n)

abbrev row := (p.sites c.kind).get c.index
abbrev frame := c.row.clause.frame
abbrev size := c.frame.slots.length

def result := c.row.result.demand c.args
def children := c.row.calls.map (fun call => call.demand c.args)

theorem source : (p.written c.kind)[c.index.val]? = some c.row.written := by
  rw [← p.sites_exact,List.getElem?_map,List.getElem?_eq_getElem c.index.isLt]
  rfl

theorem premise_count : c.children.length = c.row.written.premises.length := by
  rw [children,List.length_map,c.row.count]

theorem premise_at (i : Fin c.row.written.premises.length) :
    ∃ call : Edge p.entry c.frame.context .step,
      premise p.entry p.forms c.frame.scope (c.row.written.premises.get i) =
        .ok call.endpoints ∧ c.children[i.val]? = some (call.demand c.args) := by
  have inside := i.isLt.trans_eq c.row.count.symm
  exact ⟨_,(List.forall₂_iff_get.mp c.row.premise_order).2 i.val i.isLt inside,by
    rw [children,List.getElem?_map,List.getElem?_eq_getElem inside]; rfl⟩

variable (Γ : Tower.Ctx n)

def Legal :=
  FormationSensitive.ContextFormation p.entry.rules Γ ∧
    FormationSensitive.CtxMor p.entry.rules c.frame.context Γ c.args

theorem result_typed (h : c.Legal Γ) : c.result.Typed p.entry Γ :=
  c.row.result.typed c.args h.1 h.2

theorem children_typed (h : c.Legal Γ) :
    ∀ q ∈ c.children, q.Typed p.entry Γ := by
  intro q hq
  obtain ⟨call,_,rfl⟩ := List.mem_map.mp hq
  exact call.typed c.args h.1 h.2

structure Receipts where
  scope : Entry.ScopeProof n
  fields : Fin c.size → Evidence n

def field (i : Fin c.size) : Point n :=
  ⟨c.args i,subst c.args (c.frame.context.lookup i)⟩

def verify (h : c.Receipts) : Bool :=
  p.entry.checkScope Γ h.scope &&
    (List.finRange c.size).all (fun i => (c.field i).verify p.entry Γ (h.fields i))

theorem verify_iff : (∃ h, c.verify Γ h) ↔ c.Legal Γ := by
  constructor
  · rintro ⟨h,checked⟩
    obtain ⟨goal,fields⟩ := Bool.and_eq_true_iff.mp checked
    refine ⟨(p.entry.checkScope_iff Γ).mp ⟨_,goal⟩,fun i => ?_⟩
    exact (p.entry.sound (List.all_eq_true.mp fields i (List.mem_finRange _))).typing
  · rintro good
    obtain ⟨goal,yes⟩ := (p.entry.checkScope_iff Γ).mpr good.1
    have slots : ∀ i : Fin c.size, ∃ h, (c.field i).verify p.entry Γ h :=
      fun i => (p.entry.verify_iff _ _ _).mpr ⟨good.1,good.2 i⟩
    choose fields seen using slots
    exact ⟨⟨goal,fields⟩,Bool.and_eq_true_iff.mpr ⟨yes,List.all_eq_true.mpr (fun i _ => seen i)⟩⟩

def suggest (fuel : Nat) : Option c.Receipts := do
  let goal ← p.entry.scope Γ fuel
  let fields := fun i : Fin c.size =>
    p.entry.prove fuel Γ (c.field i).term (c.field i).type
  if ok : ∀ i, (fields i).isSome then
    let h : c.Receipts := ⟨goal,fun i => (fields i).get (ok i)⟩
    if c.verify Γ h then some h else none
  else none

theorem suggested {fuel : Nat} {h : c.Receipts} (ok : c.suggest Γ fuel = some h) :
    c.Legal Γ := by
  obtain ⟨_,_,seen⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at seen
  split at seen <;> try contradiction
  split at seen <;> try contradiction
  exact (c.verify_iff Γ).mp ⟨_,by assumption⟩

end Citation

#print axioms Citation.source
#print axioms Citation.premise_at
#print axioms Citation.verify_iff
#print axioms Citation.children_typed

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
