module

public import Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachedScopedRules
public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachedRuleQuery
public import Mettapedia.OSLF.Syntax.BindingSignatureABTReadback
public import Mettapedia.OSLF.Syntax.BindingSignatureABTSubstitution

/-!
# Reading scoped TMeTTa equations from binding trees

A constructor is resolved in a binding signature before reading its fields.
The result sort, sort of each field and sorts bound over that field are
checked by the common ABT reader. The same operation reads a contextual
unknown applied to its arguments. The reader for a right hand side is
also the reader used when activating held code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Elaboration

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration

variable {S : Signature} {κ : Keys S} {Γ : Ctx S} {s : S.Srt} {Ty : Type}

abbrev SyntaxTree (κ : Keys S) := SignatureIndexedABT.Term (CommonABT.Head (signature S (fam κ)))

/-- Both sides of an equation share the lexical site assigned by the reader. -/
structure Clause (κ : Keys S) (α : Type) where
  site : κ.Site
  lhs : α
  rhs : α

def Clause.map {α β : Type} (f : α → β) (c : Clause κ α) : Clause κ β :=
  ⟨c.site, f c.lhs, f c.rhs⟩

def equation (activate : Data κ Γ s → Comp κ Γ s Ty) (c : Clause κ (Data κ Γ s)) :
    Equation κ Γ s Ty := ⟨c.site, c.lhs, activate c.rhs⟩

variable [DecidableEq S.Srt]

def readClause (Γ : Ctx S) (s : S.Srt) (c : Clause κ (SyntaxTree κ)) :
    Option (Clause κ (Data κ Γ s)) := do
  let lhs ← CommonABT.read c.lhs Γ s
  let rhs ← CommonABT.read c.rhs Γ s
  return ⟨c.site, lhs, rhs⟩

theorem readClause_iff (c : Clause κ (SyntaxTree κ)) (d : Clause κ (Data κ Γ s)) :
    readClause Γ s c = some d ↔ d.map CommonABT.lower = c := by
  rcases c with ⟨i, l, r⟩
  rcases d with ⟨j, p, q⟩
  constructor
  · intro h
    cases hl : CommonABT.read l Γ s <;> cases hr : CommonABT.read r Γ s <;>
      simp [readClause, hl, hr] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [Clause.map, CommonABT.lower_of_read _ _ _ _ hl, CommonABT.lower_of_read _ _ _ _ hr]
  · intro eq
    simp only [Clause.map, Clause.mk.injEq] at eq
    obtain ⟨rfl, rfl, rfl⟩ := eq
    simp [readClause, CommonABT.read_lower]

/-- Every equation occurrence is read, in order. A bad clause cannot
disappear from a program that would otherwise yield a different answer. -/
theorem read_all_iff (cs : List (Clause κ (SyntaxTree κ))) (ds : List (Clause κ (Data κ Γ s))) :
    cs.mapM (readClause Γ s) = some ds ↔ ds.map (Clause.map CommonABT.lower) = cs := by
  induction cs generalizing ds with
  | nil => cases ds <;> simp
  | cons c cs ih =>
    cases ds with
    | nil => simp [List.mapM_cons, Option.bind_eq_some_iff]
    | cons d ds =>
      simp [List.mapM_cons, Option.bind_eq_some_iff, readClause_iff, ih]

def readProgram (activate : Data κ Γ s → Comp κ Γ s Ty) (cs : List (Clause κ (SyntaxTree κ))) :
    Option (Program κ Γ s Ty) := do
  let ds ← cs.mapM (readClause Γ s)
  return ⟨ds.map (equation activate), activate⟩

theorem readProgram_iff (activate : Data κ Γ s → Comp κ Γ s Ty)
    (cs : List (Clause κ (SyntaxTree κ))) (p : Program κ Γ s Ty) :
    readProgram activate cs = some p ↔ ∃ ds : List (Clause κ (Data κ Γ s)),
      ds.map (Clause.map CommonABT.lower) = cs ∧
      p.equations = ds.map (equation activate) ∧ p.reflect = activate := by
  constructor
  · intro ok
    cases h : cs.mapM (readClause Γ s) with
    | none => simp [readProgram, h] at ok
    | some ds =>
      simp [readProgram, h] at ok
      subst p
      exact ⟨ds, (read_all_iff cs ds).mp h, rfl, rfl⟩
  · rintro ⟨ds, written, eqs, active⟩
    have read := (read_all_iff cs ds).mpr written
    cases p
    simp_all [readProgram]

/-- Substitution through an arbitrary sequence of binding fields agrees
with the intrinsically scoped application at every sort. -/
theorem apply_contextual {params : Ctx S} (body : Data κ params s)
    (args : Args (signature S (fam κ)) (params.map fun t => ([], t)) Γ) :
    (SignatureIndexedABT.ScopedApplication.graft params.length
        (CommonABT.lowerSpine args) (CommonABT.lower body)).bind
        (fun tree => CommonABT.read tree Γ s) =
      some (bind (argsToSub args) body) := by
  rw [CommonABT.graft_lower (S := signature S (fam κ)) body args]
  exact CommonABT.read_lower _

/-- Ordinary MeTTa uses its atom sort and the same strategy for a dynamically
installed clause body as for an explicit activation of that text. -/
def ordinary (p : Preset) (ops : String → Bool) (source : SProgram)
    (cs : List (Clause mkeys (SyntaxTree mkeys))) :=
  readProgram (compile p ops source).reflect cs

theorem installed_body (p : Preset) (ops : String → Bool) (source : SProgram)
    (c : Clause mkeys MData) (tail : List (Clause mkeys (SyntaxTree mkeys))) (program : Program mkeys [] () MTy)
    (ok : ordinary p ops source (c.map CommonABT.lower :: tail) = some program) :
    ∃ rest, program.equations =
      ⟨c.site, c.lhs, program.reflect c.rhs⟩ :: rest := by
  obtain ⟨ds, same, eqs, active⟩ := (readProgram_iff ..).mp ok
  cases ds with
  | nil => contradiction
  | cons d ds =>
    have head := (List.cons.inj same).1
    have eq : d = c := Option.some.inj (((readClause_iff _ d).mpr head).symm.trans
      ((readClause_iff _ c).mpr rfl))
    subst d
    rw [eqs, active]
    exact ⟨_, rfl⟩

namespace Live

open Mettapedia.Languages.MeTTa.SpaceTheory
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (checkReads run)
open ReachedScopedRules (SyntaxSignature BinderForms lowerSurface)
open ReachedRuleReplay (World viewAt query sameHead)
open ReachedRuleReads (Source reached)

variable {Member Entry : Type} {k : Keys SyntaxSignature}
    (forms : BinderForms) (site : Source Member Entry → k.Site)
    (key : Source Member Entry → String → Option (Name k))

/-- The selected occurrence supplies the lexical site of each local.
Rule text is closed over its own names, never over the caller's variables. -/
def decode (occ : Source Member Entry × ReachedRuleReads.Clause) :
    Option (Clause k (SyntaxTree k)) := do
  guard (occ.2.mode == .unify)
  let lhs ← lowerSurface (fam k) forms (key occ.1) [] occ.2.head
  let rhs ← lowerSurface (fam k) forms (key occ.1) [] occ.2.body
  return ⟨site occ.1, lhs, rhs⟩

variable (activate : Data k [] () → Comp k [] () Ty) (atomOf : Entry → Atom)

def atHead (world : World Member Entry) (head : String) : Option (Program k [] () Ty) := do
  let selected := reached world.forms (sameHead (world.aliases head)) head atomOf world.visible
  let trees ← selected.mapM (decode forms site key)
  readProgram activate trees

/-- Content-sensitive reuse of a compiled head, including the case where
the selected list is empty. The scope vocabulary and interpretation stay fixed. -/
theorem stable [DecidableEq Member] [DecidableEq Entry]
    (before now : World Member Entry) (head : String)
    (valid : checkReads (viewAt atomOf now) (run (viewAt atomOf before) (query head)).reads = true) :
    atHead forms site key activate atomOf now head = atHead forms site key activate atomOf before head := by
  unfold atHead
  rw [ReachedRuleReplay.replay_exact atomOf before now head valid]

/-- Selection by postings, lexical lowering and checked reading together.
The list equality keeps the contribution of every duplicate clause. -/
theorem atHead_iff (world : World Member Entry) (head : String) (p : Program k [] () Ty) :
    atHead forms site key activate atomOf world head = some p ↔
      ∃ ds : List (Clause k (Data k [] ())),
        ((ProfiledRuleReads.candidates world.forms (sameHead (world.aliases head)) head atomOf
          world.visible).filterMap (ReachedRuleReads.atOccurrence world.forms
            (sameHead (world.aliases head)) head atomOf)).mapM (decode forms site key) =
              some (ds.map (Clause.map CommonABT.lower)) ∧
        p.equations = ds.map (equation activate) ∧ p.reflect = activate := by
  unfold atHead
  rw [← ReachedRuleReads.reached_eq_candidates]
  cases h : (reached world.forms (sameHead (world.aliases head)) head atomOf world.visible).mapM
      (decode forms site key) with
  | none => simp [h]
  | some trees =>
    simp only [h, Option.some.injEq]
    change readProgram activate trees = some p ↔ _
    rw [readProgram_iff]
    exact exists_congr fun d => and_congr_left fun _ => eq_comm

end Live

end Mettapedia.Languages.MeTTa.ContextualTransform.TMeTTa.Elaboration
