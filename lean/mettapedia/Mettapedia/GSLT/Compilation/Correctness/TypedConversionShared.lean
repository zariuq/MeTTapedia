module

public import Mettapedia.GSLT.Compilation.Correctness.TypedConversionFormation
public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUseShared

/-! # Converted equation premises of a dependent caller

The finite submitted tree accompanies the existing object and caller
receipts. All column values of a query inhabit their declared categories
in a common extension of that caller. Each equality port also has a
common telescope for its two objects, even inside another child call.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram.Law

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open ModuleGrammar (Files Reader)
open DependentJudgments
open ScopedEquationExecution (Orientation)
open ResolvedEquations.Use (Receipt endpoint)

variable {files : Files Atom} {r : Reading files} {γ : r.Caller}
  {a : Term γ.depth} (p : r.ObjectProgram) (q : r.Boundary γ a a)
  (B : p.LawTable) (i : Fin B.language.equations.length)
  (side : Orientation) (env : Engine.RelationEnv) (domain : Objects.Domain)
  (s t : Pattern) (d : Receipt) (gs : List (TypedConversion.Tree B.rules.Site))

def WithPorts (provider : Engine.RelationEnv) :=
  TypedConversion.Law.Source (B.visit i) side .all
    (Objects.typing r.language.entry γ.context domain p.signature)
    q.context.reverse s t d provider B.rules (equivalentSetoid provider B.language) gs

abbrev PortEvent := {e : Event p q B i side env domain s t d //
  WithPorts p q B i side domain s t d gs (e.supply.provider env)}

variable (h : Objects.Advice)

def replayPorts (rank k : Nat) : Option (PortEvent p q B i side env domain s t d gs) := do
  let e ← explore p q B i side env domain s t d h rank
  let supply := e.supply.provider env
  let check := TypedConversion.Law.replay (B.visit i) side .all q.context.reverse s t d
    supply B.rules gs (Objects.inspect r.language.entry γ.context domain p.signature h)
    (TypedConversion.conditional supply B.language [s,t])
  if ok : check.run k then return ⟨e,check.sound k ok⟩
  else none

theorem ports_discovered (z : PortEvent p q B i side env domain s t d gs) :
    ∃ n k, replayPorts p q B i side env domain s t d gs h n k = some z := by
  obtain ⟨e,typed⟩ := z
  obtain ⟨n,seen⟩ := Event.discovered p q B i side env domain s t d h e
  let check := TypedConversion.Law.replay (B.visit i) side .all q.context.reverse s t d
    (e.supply.provider env) B.rules gs (Objects.inspect r.language.entry γ.context domain p.signature h)
    (TypedConversion.conditional (e.supply.provider env) B.language [s,t])
  obtain ⟨k,accepted⟩ := check.complete typed
  have success := accepted k le_rfl
  unfold check at success
  refine ⟨n,k,?_⟩
  simp only [replayPorts,seen,bind,Option.bind_some,dite_eq_left success]
  rfl

def PortSource :=
  r.Ready γ ∧
  Objects.Admissible r.language.entry γ.context s a ∧
  Objects.Admissible r.language.entry γ.context t a ∧
  (endpoint (B.visit i)).toOption = some q.input ∧
  ∃ batch : (r.supply γ env B.language).Batch, WithPorts p q B i side domain s t d gs batch.provider

theorem port_event_iff :
    Nonempty (PortEvent p q B i side env domain s t d gs) ↔
      PortSource p q B i side env domain s t d gs := by
  constructor
  · rintro ⟨⟨z,typed⟩⟩
    let batch : (r.supply γ env B.language).Batch :=
      ⟨_,(r.batch γ _).mp ⟨z.supply.answers,rfl,z.supply.approved⟩⟩
    exact ⟨z.supply.ready,(Objects.formed_iff ..).mp ⟨z.left⟩,(Objects.formed_iff ..).mp ⟨z.right⟩,
      z.category,batch,typed⟩
  · rintro ⟨ready,start,finish,sort,⟨rows,approved⟩,typed⟩
    obtain ⟨e,good⟩ := (r.submitted_iff γ).mpr ready
    obtain ⟨ps,rfl,answers⟩ := (r.batch γ rows).mpr approved
    obtain ⟨x⟩ := (Objects.formed_iff ..).mpr start
    obtain ⟨y⟩ := (Objects.formed_iff ..).mpr finish
    have execution := TypedConversion.Law.projects (B.visit i) side .all _ q.context.reverse
      s t d _ B.rules _ gs (fun _ => rfl) typed
    exact ⟨⟨⟨⟨e,good,ps,answers⟩,x,y,sort,execution⟩,typed⟩⟩

theorem ports_from_source (R : Reader) (input : Files String) :
    (∃ n tree, (tree,⟨files,r⟩) ∈ R.enumerate input choose n ∧
      r.objects = .ok p ∧ r.boundary γ a a = some q ∧
      ∃ j k z, replayPorts p q B i side env domain s t d gs h j k = some z) ↔
      R.Parses input files ∧ PortSource p q B i side env domain s t d gs := by
  rw [← port_event_iff,← r.issued]
  constructor
  · rintro ⟨n,tree,parsed,_,_,_,_,z,_⟩
    exact ⟨⟨n,tree,parsed⟩,⟨z⟩⟩
  · rintro ⟨⟨n,tree,parsed⟩,⟨z⟩⟩
    obtain ⟨j,k,found⟩ := ports_discovered p q B i side env domain s t d gs h z
    exact ⟨n,tree,parsed,r.objects_issued p,r.boundary_read γ a a q,j,k,z,found⟩

variable (z : PortEvent p q B i side env domain s t d gs)
include z

theorem comparisons (ab : Pattern × Pattern)
    (cited : ab ∈ (TypedConversion.Tree.obligations gs).equalities) :
    ∃ Δ ty, ∃ D : Objects.Telescope,
      Objects.Opens r.language.entry γ.context domain Δ D ∧
      Objects.Inhabits r.language.entry D.2 ab.1 ty ∧
      Objects.Inhabits r.language.entry D.2 ab.2 ty := by
  obtain ⟨Δ,ty,⟨_,D,left,one⟩,_,E,right,two⟩ :=
    (TypedConversion.Law.sorted z.property).equalities ab cited
  cases Option.some.inj (left.symm.trans right)
  obtain ⟨outer,xs,read,shape,extension⟩ := (Objects.frame_iff ..).mp left
  exact ⟨xs,ty,D,extension,one,two⟩

theorem columns (u : TypedConversion.Query) (cited : u ∈ TypedConversion.Tree.replies gs) :
    ∃ Δ ts, ∃ D : Objects.Telescope,
      Objects.Opens r.language.entry γ.context domain Δ D ∧
      List.Forall₂ (Objects.Inhabits r.language.entry D.2) u.use.result ts ∧
      List.Forall₂ (Objects.Inhabits r.language.entry D.2) u.shown ts ∧
      List.Forall₂ (Objects.Inhabits r.language.entry D.2) u.filled ts := by
  obtain ⟨Δ,ts,fields⟩ := (TypedConversion.Law.sorted z.property).queries u cited
  obtain ⟨filled,returned,shown⟩ := fields
  cases ts with
  | nil =>
    have empty {xs : List Pattern} {P : Pattern → TypeExpr → Prop} (proof : List.Forall₂ P xs []) :
        xs = [] := by cases proof; rfl
    refine ⟨[],[],⟨_,γ.context⟩,.current,?_⟩
    rw [empty filled,empty returned,empty shown]
    exact ⟨.nil,.nil,.nil⟩
  | cons ty tail =>
    have first : ∃ D : Objects.Telescope,
        Objects.frame r.language.entry γ.context domain (Δ ++ q.context.reverse) = some D := by
      generalize u.use.result = xs at returned
      cases returned with
      | cons head _ =>
        obtain ⟨D,same,_⟩ := head.2
        exact ⟨D,same⟩
    obtain ⟨D,seen⟩ := first
    obtain ⟨outer,xs,read,shape,extension⟩ := (Objects.frame_iff ..).mp seen
    have atD (x : Pattern) (a : TypeExpr)
        (typed : Objects.typing r.language.entry γ.context domain p.signature
          (Δ ++ q.context.reverse) x a) :
        Objects.Inhabits r.language.entry D.2 x a := by
      obtain ⟨E,found,ok⟩ := typed.2
      cases Option.some.inj (seen.symm.trans found)
      exact ok
    exact ⟨xs,_,D,extension,returned.imp atD,shown.imp atD,filled.imp atD⟩

theorem citations :
    let ports := TypedConversion.Tree.obligations gs
    (TypedConversion.Tree.replies gs).map TypedConversion.Query.use = ports.queries ∧
      (∀ j : Fin ports.queries.length, let u := ports.queries.get j
        RelationReads.Available B.language env u ∨
          ∃ c ∈ z.val.supply.answers, c.use = u ∧ r.approved γ c) ∧
      ∀ ab ∈ ports.equalities,
        (equivalentSetoid (z.val.supply.provider env) B.language).r ab.1 ab.2 := by
  obtain ⟨⟨queries,pairs⟩,_⟩ := TypedConversion.Law.support z.property
  refine ⟨(TypedConversion.Law.sorted z.property).ordered,?_,pairs⟩
  intro j
  have seen := queries _ (List.get_mem _ j)
  rcases (RelationReads.extend_iff _ _).mp seen with localAnswer | cited
  · exact .inl localAnswer
  · obtain ⟨c,member,same⟩ := List.mem_map.mp cited
    exact .inr ⟨c,member,same,List.all_eq_true.mp z.val.supply.approved _ member⟩

#print axioms ports_from_source
#print axioms comparisons
#print axioms columns
#print axioms citations

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading.ObjectProgram.Law
