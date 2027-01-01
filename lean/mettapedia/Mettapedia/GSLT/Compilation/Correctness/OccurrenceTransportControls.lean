module

public import Mettapedia.GSLT.Compilation.Correctness.OccurrenceTransport
public import Mettapedia.GSLT.Compilation.Correctness.LocalCompletionControls

/-!
# One declaration visited twice with different receiving sites

The first program calls the same child twice. The second program puts
the parent first and offers two distinct child declarations. Both
children require the same provider tuple. An additional constructor
and changes to unused parameters exercise formation transport.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedConversion.Splits

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep Engine
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType)
open TypedOccurrences.EmptySort (obj constant a b)
open TypedFirings (compile)

def v := TypeExpr.base "V"
def h := TypeExpr.base "H"

def child (name : String) : RewriteRule :=
  ⟨name,[],[.relationQuery "ok" [a]],a,b,none⟩

def parent (params : List (String × TypeExpr)) : RewriteRule :=
  ⟨"Parent",params,[.congruence a b,.congruence a b],b,a,none⟩

def aliasLaw : Equation := ⟨"Alias",[],[],b,a,some ⟨[],[]⟩⟩

def earlier := LanguageDef.Source.ofRows "Earlier" [.plain "T",.plain "V",.plain "H"]
  [constant "A",constant "B"] [aliasLaw] [child "Use",parent [("v",v),("h",h)]]
def later := LanguageDef.Source.ofRows "Later" [.plain "T",.plain "V",.plain "H"]
  [constant "C",constant "A",constant "B"] [aliasLaw]
  [parent [("x",h),("y",v),("z",v)],child "Left",child "Right"]

def old := (TypedOccurrenceReader.read earlier [⟨"ok",[obj]⟩]).toOption.get (by decide +kernel)
def new := (TypedOccurrenceReader.read later [⟨"ok",[obj]⟩]).toOption.get (by decide +kernel)
def use : old.sites.Site := (ModuleReplay.accept old {position := 0}).get (by decide +kernel)
def topSite : old.sites.Site := (ModuleReplay.accept old {position := 1}).get (by decide +kernel)
def root : new.sites.Site := (ModuleReplay.accept new {position := 0}).get (by decide +kernel)
def left : new.sites.Site := (ModuleReplay.accept new {position := 1}).get (by decide +kernel)
def right : new.sites.Site := (ModuleReplay.accept new {position := 2}).get (by decide +kernel)

inductive Point where
  | outer | first | second

def before : Point → old.sites.Site
  | .outer => topSite
  | .first | .second => use

def after : Point → new.sites.Site
  | .outer => root
  | .first => left
  | .second => right

def asked : RelationReads.Use := ⟨"ok",[a],[a]⟩
def claim : Query := ⟨asked,[a],[],[a]⟩
def callAt (i : Point) : Tree Point :=
  .call ⟨a,a,b,b,b⟩ (.rule i [] [.query claim []]) [] []
def history : Tree Point := .rule .outer [] [callAt .first,callAt .second]

def table (extra : Bool) : RelationEnv :=
  ⟨fun name args => if name == "ok" && args == [a] then [[a]] else
    if extra && name == "unused" then [[b]] else []⟩

abbrev start := HasType earlier .empty
abbrev finish := HasType later .empty

def literalEq : Conversion ⊥ := fun x y => OpenTypingSearch.Test.exactTest (x = y)

theorem issued :
    Step (source (table true) old.sites) .all start ⊥ [v,h] obj obj b a
      (history.relabel before) := by
  apply (step_iff ..).mp
  exact (Replay.step (machine (compile (table true) old.sites)) .all
    (OpenTypingSearch.typed earlier .empty) literalEq [v,h] obj obj b a
    (history.relabel before)).sound 17 (by decide +kernel)

theorem typed {Γ p c} (ok : start Γ p c) : finish Γ p c :=
  ok.of_terms_subset (by
    change [constant "A",constant "B"] ⊆ [constant "C",constant "A",constant "B"]
    exact List.subset_cons_of_subset _ (List.Subset.refl _))

theorem aligns : Aligned old.sites new.sites before after history := by
  have rules (i : Point) : (compile .empty new.sites).code (after i) =
      (compile .empty old.sites).code (before i) := by
    change ScopedPremiseCorrespondence.RequestInputs.encode .schematic (new.sites.rule (after i)) =
      ScopedPremiseCorrespondence.RequestInputs.encode .schematic (old.sites.rule (before i))
    have r0 : new.sites.rule root = parent [("x",h),("y",v),("z",v)] := by decide +kernel
    have r1 : new.sites.rule left = child "Left" := by decide +kernel
    have r2 : new.sites.rule right = child "Right" := by decide +kernel
    have p0 : old.sites.rule use = child "Use" := by decide +kernel
    have p1 : old.sites.rule topSite = parent [("v",v),("h",h)] := by decide +kernel
    cases i <;> simp only [before,after,r0,r1,r2,p0,p1] <;> rfl
  have atPoint (i : Point) : Corresponds (compile .empty old.sites) (compile .empty new.sites)
      (before i) (after i) [] := by
    refine ⟨rules i,?_,?_,?_,fun _ _ _ _ known => False.elim (known rfl),?_⟩
    all_goals cases i <;> decide +kernel
  intro u mem
  change u ∈ [(.outer,[]),(.first,[]),(.second,[])] at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact atPoint _
  rcases List.mem_cons.mp mem with rfl | mem
  · exact atPoint _
  cases List.mem_singleton.mp mem
  exact atPoint _

def step (env : RelationEnv) :=
  Step (machine (compile env new.sites)) .all finish ⊥ [v,h] obj obj b a (history.relabel after)

theorem required (env : RelationEnv) :
    history.ports.available env later ⊥ ↔ [a] ∈ env.tuples "ok" [a] := by
  have reads : history.ports.queries = [asked,asked] := by decide +kernel
  have changes : history.ports.equalities =
      [(a,a),(b,b),(a,a),(b,b),(a,a),(b,b),(a,a),(b,b)] := by decide +kernel
  rw [ConversionReads.Ports.available,reads,changes]
  simp [ConversionReads.Accepts,RelationReads.Available,asked,builtinRelationTuples]

theorem supported (env : RelationEnv) : step env ↔ [a] ∈ env.tuples "ok" [a] :=
  (step_iff_ports typed aligns issued).trans (required env)

theorem replayed : step (table false) := by
  rw [supported]
  decide +kernel

theorem missing : ¬ step .empty := by
  rw [supported]
  decide +kernel

theorem crossed : ¬ step ⟨fun _ _ => [[b]]⟩ := by
  rw [supported]
  decide +kernel

def original := (history.relabel before).witness (index (compile (table true) old.sites))
def moved := (history.relabel after).witness (index (compile (table false) new.sites))

theorem receipt : TypedFirings.Fires (compile (table false) new.sites) finish
    [v,h] obj obj b moved a [root,left,right] :=
  occurrence_firing typed aligns issued ((required _).mpr (by decide +kernel))

open AuthoredStages.RuleObservations (positions)

/-- The children started at the same ordinal. No function of that
ordinal alone can select both destinations of this derivation. -/
theorem split : positions original = [1,0,0] ∧ positions moved = [0,1,2] ∧
    ¬ ∃ rename : Nat → Nat, (positions original).map rename = positions moved := by
  have p : positions original = [1,0,0] := by decide +kernel
  have q : positions moved = [0,1,2] := by decide +kernel
  refine ⟨p,q,?_⟩
  rw [p,q]
  rintro ⟨f,eq⟩
  simp at eq
  omega

/-- An answer equal to the requested operand can also support the
same rule. The receipt records the conversion it actually used. -/
def representative (p : Pattern) := if p = b then a else p
abbrev pairEq := Setoid.ker representative
def pairTest : Conversion pairEq := fun x y =>
  OpenTypingSearch.Test.exactTest (representative x = representative y)

def offered : RelationEnv := ⟨fun name args =>
  if name == "ok" && args == [a] then [[b]] else []⟩

def otherClaim : Query := ⟨⟨"ok",[a],[b]⟩,[a],[],[a]⟩
def changedCall (i : Point) : Tree Point :=
  .call ⟨a,a,b,b,b⟩ (.rule i [] [.query otherClaim []]) [] []
def changed : Tree Point := .rule .outer [] [changedCall .first,changedCall .second]

private theorem checked :
    Step (source offered old.sites) .all start pairEq [v,h] obj obj b a
      (changed.relabel before) := by
  apply (step_iff ..).mp
  exact (Replay.step (machine (compile offered old.sites)) .all
    (OpenTypingSearch.typed earlier .empty) pairTest [v,h] obj obj b a
    (changed.relabel before)).sound 17 (by decide +kernel)

theorem obligations (l : LanguageDef.Source) (env : RelationEnv) (U : EquationClosure.Theory) :
    changed.ports.available env l U ↔ [b] ∈ env.tuples "ok" [a] ∧ U.r b a := by
  have calls : changed.ports.queries = [otherClaim.use,otherClaim.use] := by decide +kernel
  have eqs : changed.ports.equalities =
      [(a,a),(b,b),(b,a),(b,b),(a,a),(b,b),(b,a),(b,b)] := by decide +kernel
  rw [ConversionReads.Ports.available,calls,eqs]
  simp [ConversionReads.Accepts,RelationReads.Available,otherClaim,builtinRelationTuples]
theorem installed (l : LanguageDef.Source) (decl : aliasLaw ∈ l.equations) : (equivalentSetoid offered l).r b a := by
  have used : EquationClosure.Instance .schematic offered l (equivalentSetoid offered l)
      aliasLaw .forward 0 b a := by
    unfold EquationClosure.Instance
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨rfl,[],by decide +kernel,[],_,.equationalNil _,by decide +kernel⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨aliasLaw,decl,.forward,0,used⟩))

theorem changed_issued :
    Step (source offered old.sites) .all start (equivalentSetoid offered earlier)
      [v,h] obj obj b a (changed.relabel before) := by
  apply (supportStep _ checked).2
  rw [Tree.ports_relabel,obligations]
  exact ⟨by decide +kernel,installed earlier (by decide +kernel)⟩

theorem changed_iff (env : RelationEnv) (U : EquationClosure.Theory) :
    Step (machine (compile env new.sites)) .all finish U [v,h] obj obj b a
        (changed.relabel after) ↔ [b] ∈ env.tuples "ok" [a] ∧ U.r b a := by
  have plan : Aligned old.sites new.sites before after changed := aligns
  exact (step_iff_ports typed plan changed_issued).trans (obligations ..)

theorem converted :
    Step (machine (compile offered new.sites)) .all finish
      (equivalentSetoid offered later) [v,h] obj obj b a (changed.relabel after) :=
  (changed_iff ..).mpr ⟨by decide +kernel,installed later (by decide +kernel)⟩

theorem no_conversion :
    ¬ Step (machine (compile offered new.sites)) .all finish
      ⊥ [v,h] obj obj b a (changed.relabel after) := by
  rw [changed_iff]
  exact fun h => (by decide : b ≠ a) h.2

/-- An unrelated proof reaches the same result. The receiver still
cannot replace the cited tuple with the one from that proof. -/
theorem wrong_receipt :
    step (table false) ∧ ¬ Step (machine (compile (table false) new.sites)) .all finish
      (equivalentSetoid (table false) later) [v,h] obj obj b a (changed.relabel after) := by
  refine ⟨replayed,?_⟩
  rw [changed_iff]
  exact fun h => (by decide +kernel : [b] ∉ (table false).tuples "ok" [a]) h.1

#print axioms wrong_receipt
#print axioms changed_issued
#print axioms changed_iff
#print axioms converted
#print axioms no_conversion
#print axioms supported
#print axioms missing
#print axioms crossed
#print axioms split
#print axioms receipt
#print axioms issued
#print axioms aligns

end Mettapedia.GSLT.Compilation.Correctness.TypedConversion.Splits
