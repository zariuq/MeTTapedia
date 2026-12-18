module

public import Mettapedia.GSLT.Compilation.Correctness.InterpretationCertificates

/-!
# Enumerating interpretations from a finite contextual presentation

The source supplies finite lists of generators and rules. The target
supplies encodings of names, sites and operators. Each rule has only
finitely many formal parameters. Neither an enumeration of successful
interpretations nor a decision procedure for derivability is supplied.

A trial decodes candidate templates, a caller assignment and one shared
proof graph for each rule. Checking yields an interpretation that acts
on every open term and every derivation. Every such interpretation is
obtained at some rank.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open _root_.CategoryTheory
open Mettapedia.OSLF.Binding (Signature Ctx MetaArity Term Args withMetas DerivedSigMor mapArities)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Operator Assignment)
open Mettapedia.OSLF.Binding.DerivedSigMor
  (probe probeArgs recover recoverArgs recover_probe recover_probeArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ContextualEnumeration (Slots)
open TheoryMaps (JudgmentMap)
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)

variable {A B : ContextualPresentation}

/-- Each finite family uses its author's order of declarations. -/
structure Basis (A : ContextualPresentation) where
  sorts : Numbering A.binding.Srt
  operators : ∀ s, Numbering (A.binding.Op s)
  heads : Numbering A.Head
  caller : Slots A.frame
  sites : Numbering A.rules.Site
  locals : ∀ i, Slots (A.rules.rule i).frame

structure Description (B : ContextualPresentation) where
  sorts : Encodable B.binding.Srt
  operators : ∀ s, Encodable (B.binding.Op s)
  heads : Encodable B.Head
  caller : Encodable B.frame.Names
  sites : Encodable B.rules.Site
  locals : ∀ i, Slots (B.rules.rule i).frame

namespace Description

def names (e : Description B) : DecidableNames B :=
  ⟨@Encodable.decidableEqOfEncodable _ e.sorts,fun s => @Encodable.decidableEqOfEncodable _ (e.operators s),
    @Encodable.decidableEqOfEncodable _ e.heads,@Encodable.decidableEqOfEncodable _ e.caller⟩

end Description

namespace Basis

variable (b : Basis A) (e : Description B)

def generators : FiniteGenerators A :=
  ⟨Fintype.ofEquiv _ b.sorts.item,fun i => Fintype.ofEquiv _ (b.operators i).item,
    Fintype.ofEquiv _ b.heads.item,Fintype.ofEquiv _ b.caller.nameAt⟩

@[instance_reducible] def family {I : Type} (order : Numbering I) (values : I → Type)
    (codes : ∀ i, Encodable (values i)) : Encodable (∀ i, values i) := by
  letI : ∀ i, Encodable (values i) := codes
  exact Encodable.ofEquiv _ (Equiv.piCongrLeft values order.item).symm

section Syntax

variable {S : Signature} [∀ s, Encodable (S.Op s)] [DecidableEq S.Srt]

@[instance_reducible] def slotOperators (M : List (MetaArity S)) :
    ∀ s, Encodable ((signature S M.get).Op s) := fun s => by
  letI := ContextualEnumeration.parameter (S := S) ⟨Fin M.length,M.get⟩ s
  exact inferInstanceAs (Encodable (S.Op s ⊕ Operator M.get s))

@[instance_reducible] def templates (M : List (MetaArity S)) (s : S.Srt) :
    Encodable (Term (withMetas S M) [] s) := by
  letI := slotOperators M
  letI : DecidableEq (signature S M.get).Srt := inferInstanceAs (DecidableEq S.Srt)
  letI : Encodable (Term (signature S M.get) [] s) := ContextualEnumeration.terms
  exact Encodable.ofLeftInverse probe recover recover_probe

@[instance_reducible] def arguments (M : List (MetaArity S)) :
    Encodable (Args S M []) where
  encode xs := Encodable.encode (ContextualEnumeration.width xs,ContextualEnumeration.arguments xs)
  decode n := (Encodable.decode n : Option (Nat × Nat)).bind fun p =>
    ContextualEnumeration.readArgs [] M p.1 p.2
  encodek xs := by
    rw [Encodable.encodek]
    exact ContextualEnumeration.arguments_exact xs _ le_rfl

@[instance_reducible] def tuples (M N : List (MetaArity S)) :
    Encodable (Args (withMetas S M) N []) := by
  letI := slotOperators M
  letI : DecidableEq (signature S M.get).Srt := inferInstanceAs (DecidableEq S.Srt)
  letI : Encodable (Args (signature S M.get) N []) := arguments (S := signature S M.get) N
  exact Encodable.ofLeftInverse probeArgs recoverArgs recover_probeArgs

end Syntax

abbrev Objects (A B : ContextualPresentation) (f : A.binding.Srt → B.binding.Srt) :=
  ∀ s (op : A.binding.Op s),
    Term (withMetas B.binding (mapArities f (A.binding.arity op))) [] (f s)

@[instance_reducible] def objects : Encodable (DerivedSigMor A.binding B.binding) := by
  letI := e.operators
  letI := e.names.sorts
  letI : Encodable (A.binding.Srt → B.binding.Srt) :=
    family b.sorts _ (fun _ => e.sorts)
  letI : ∀ f, Encodable (Objects A B f) := fun f =>
    family b.sorts _ fun s => family (b.operators s) _ fun op =>
      templates (S := B.binding) (mapArities f (A.binding.arity op)) (f s)
  exact Encodable.ofEquiv (Σ f, Objects A B f)
    ⟨fun g => ⟨g.sortMap,fun _ op => g.template op⟩,
      fun p => ⟨p.1,fun {s} op => p.2 s op⟩,fun _ => rfl,fun _ => rfl⟩

abbrev Arguments (A B : ContextualPresentation) (F : DerivedSigMor A.binding B.binding)
    (h : A.Head → B.Head) :=
  ∀ i, Args (withMetas B.binding (mapArities F.sortMap (A.arity i))) (B.arity (h i)) []

@[instance_reducible] def forms : Encodable (JudgmentMap A.arity B.arity) := by
  letI := e.operators
  letI := e.names.sorts
  letI := b.objects e
  letI : Encodable (A.Head → B.Head) := family b.heads _ (fun _ => e.heads)
  letI : ∀ F h, Encodable (Arguments A B F h) := fun F h =>
    family b.heads _ fun i =>
      tuples (S := B.binding) (mapArities F.sortMap (A.arity i)) (B.arity (h i))
  exact Encodable.ofEquiv (Σ F h, Arguments A B F h)
    ⟨fun j => ⟨j.morphism,j.head,j.arguments⟩,fun p => ⟨p.1,p.2.1,p.2.2⟩,
      fun _ => rfl,fun _ => rfl⟩

/-- An operation template, a tuple per judgment head and one assignment
to the source unknowns. -/
@[instance_reducible] def candidates : Encodable (Candidate A B) := by
  letI := e.operators
  letI := e.names.sorts
  letI := e.caller
  letI := b.forms e
  letI : ∀ g : JudgmentMap A.arity B.arity,
      Encodable (Assignment (g.frame A.frame).arity B.frame.arity) :=
    fun g => ContextualEnumeration.assignments B.frame (g.frame A.frame)
      ⟨b.caller.count,b.caller.nameAt⟩
  exact Encodable.ofEquiv (Σ g : JudgmentMap A.arity B.arity,
      Assignment (g.frame A.frame).arity B.frame.arity)
    ⟨fun p => ⟨p.forms,p.assign⟩,fun p => ⟨p.1,p.2⟩,fun _ => rfl,fun _ => rfl⟩

def trials (f : Candidate A B) (i : A.rules.Site) : Enumeration (f.localTheory i) := by
  letI := e.operators
  letI := e.names.sorts
  letI := e.names.operations
  letI := e.names.heads
  letI := e.sites
  letI : Encodable (f.localTheory i).frame.Names :=
    Encodable.ofEquiv _ (b.locals i).nameAt.symm
  letI : DecidableEq (f.localTheory i).frame.Names := Encodable.decidableEqOfEncodable _
  exact Enumeration.canonical (f.localTheory i) e.locals

def atRank (n : Nat) : Option (A ⟶ B) :=
  let (maps,evidence) := diagonal n
  ((b.candidates e).decode maps).bind fun f => f.certify (b.trials e f) b.sites evidence

/-- Every interpretation is discovered, including those whose source
rules become derived rules using multiple target steps. -/
theorem complete (f : A ⟶ B) : ∃ n, b.atRank e n = some f := by
  let p := underlying f
  obtain ⟨d,seen⟩ := (p.certify_iff (b.trials e p) b.sites f).mpr rfl
  obtain ⟨n,num⟩ := exists_diagonal_eq ((b.candidates e).encode p) d
  exact ⟨n,by simp [atRank,num,Encodable.encodek,seen]⟩

#print axioms templates
#print axioms candidates
#print axioms complete

end Basis

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
