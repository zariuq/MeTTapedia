module

public import Mettapedia.Languages.Lean.Spec.FamilyBasis
public import Mettapedia.Languages.Lean.Spec.Versions.Independent
public import Mettapedia.Languages.Lean.Spec.Versions.MarkedSupport

/-!
# Reusing an entire declaration after growth of a theory

The old positive evidence can be transported. The target still
has to have room for the declaration. This holds for a single
constant, simultaneous definitions, a quotient installation and an
inductive family including nested containers. A family retains the
same set of active equations after transport.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.DeclarationGrowth

open Revision Block
open Revision.Layout (Request Permissions)
open Theory (RuleTyped LawChecked)
open _root_.Lean (DefinitionSafety Name)

variable {t u : Theory} {r : Request} {p : AxiomPolicy}
    {E F : Env} {index later : Permissions} {U : Nat}
    {c : ConstInfo} {s : DefinitionSafety} {ds : List MutualDef} {df : Equation}

theorem extend (larger : E.LE F) (c : ConstInfo) : (E.extend c).LE (F.extend c) := by
  refine ⟨?_,larger.quotInit⟩
  intro n d hit
  rw [Env.lookup_extend] at hit ⊢
  by_cases same : n = c.name
  · rw [ite_eq_left same] at hit ⊢
    exact hit
  · rw [ite_eq_right same] at hit ⊢
    exact larger.lookup hit

theorem records (larger : E.LE F) (cs : List ConstInfo) :
    (cs.foldl Env.extend E).LE (cs.foldl Env.extend F) := by
  induction cs generalizing E F with
  | nil => exact larger
  | cons c cs ih => exact ih (extend larger c)

theorem append (more : Grows t u) (cs : List ConstInfo) :
    Grows (t.append cs) (u.append cs) :=
  ⟨more.revision,more.projection,records more.names cs,more.features,more.equations⟩

theorem single (more : Grows t u) (free : isQuotFamily c.name = false)
    (accepted : Single p t c) : Single p u c :=
  Independent.transport more accepted
    (Independent.allowed_grows more (Independent.allowed_of_single accepted free))

theorem simultaneous (more : Grows t u)
    (free : ∀ ci ∈ mutualInfos U s ds, u.env.lookup ci.name = none)
    (group : Mutual p t U s ds) : Mutual p u U s ds := by
  refine ⟨group.nonempty,group.safety,group.allowUnsafe,group.allowPartial,group.reserved,
    free,group.distinct,?_,?_,?_⟩
  · intro d m
    obtain ⟨type,value,scope,terms⟩ := group.scope d m
    exact ⟨type,value,scope,more.allowed terms⟩
  · exact fun d m => Derives.weakenTheory more (group.domains d m)
  · exact fun d m => Marked.Body.grow (append more _) (group.bodies d m)

theorem permissions (r : Request)
    (keep : ∀ ⦃n f⦄, index n = some f → later n = some f) :
    ∀ ⦃n f⦄, r.extend index n = some f → r.extend later n = some f := by
  intro n f hit
  unfold Request.extend at hit ⊢
  cases found : r.lookup n with
  | none => rw [found] at hit; exact keep hit
  | some => rw [found] at hit; exact hit

theorem unchanged (more : Grows t u) (checked : Family p t r) :
    r.active (r.extend u.index) = r.active (r.extend t.index) :=
  (Request.stable checked.known (permissions r more.features)).2

theorem basis (more : Grows t u)
    (free : ∀ ci ∈ r.records, u.env.lookup ci.name = none)
    (input : FamilyBasis.Basis p t r) : FamilyBasis.Basis p u r := by
  refine ⟨input.shape,input.copies.grow more.features,input.permitted,free,
    input.distinct,input.reserved,?_,input.laid.mono (fun _ h => h.grow more)⟩
  exact input.formed.mono (fun _ _ _ _ _ h => Derives.weakenTheory more h)
    (fun _ h => h.grow more) (fun _ _ _ _ _ h => Derives.weakenTheory (append more _) h)

theorem family (more : Grows t u) (ok : u.Valid)
    (free : ∀ ci ∈ r.records, u.env.lookup ci.name = none)
    (checked : Family p t r) : Family p u r :=
  (basis more free (FamilyBasis.of_family checked)).family ok

theorem add (more : Grows t u) (checked : Family p t r) :
    Grows (addFamily t r) (addFamily u r) := by
  refine ⟨more.revision,more.projection,records more.names r.records,
    permissions r more.features,?_⟩
  intro origin df prior
  rcases prior with old | next
  · exact .inl (more.equations old)
  · right
    change incoming t r origin df at next
    rw [incoming,unchanged more checked]
    exact next

theorem typed (more : Grows t u) (law : RuleTyped t df) : RuleTyped u df :=
  ⟨law.levels,law.left.weakenTheory more,law.right.weakenTheory more⟩

theorem quotient_signature (more : Grows t u) :
    Grows (quotientSignature t) (quotientSignature u) := by
  refine ⟨more.revision,more.projection,?_,more.features,more.equations⟩
  change (t.revision.install t.env).LE (u.revision.install u.env)
  rw [more.revision]
  exact ⟨(records more.names u.revision.quotientConstants).lookup,id⟩

theorem ready (more : Grows t u) (start : t.revision.Ready t.env)
    (uninitialized : u.env.quotInit = false)
    (free : ∀ ci ∈ u.revision.quotientConstants, u.env.lookup ci.name = none) :
    u.revision.Ready u.env :=
  ⟨uninitialized,EqInstalled.mono more.names start.2.1,free⟩

theorem quotient (more : Grows t u)
    (law : LawChecked (quotientSignature t) .quotient quotEqn) :
    LawChecked (quotientSignature u) .quotient quotEqn :=
  ⟨typed (quotient_signature more) law.toRuleTyped,(quotient_signature more).enabled law.enabled⟩

theorem install (more : Grows t u) : Grows (addQuotient t) (addQuotient u) := by
  have move := quotient_signature more
  refine ⟨move.revision,move.projection,move.names,move.features,?_⟩
  intro o df found
  rcases found with old | fresh
  · exact .inl (move.equations old)
  · exact .inr fresh

end Mettapedia.Languages.Lean.Spec.DeclarationGrowth
