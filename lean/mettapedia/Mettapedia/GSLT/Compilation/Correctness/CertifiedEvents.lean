import Mettapedia.GSLT.Compilation.Correctness.CertifiedApplications
import Mettapedia.GSLT.Compilation.Correctness.CertifiedProjection
import Mettapedia.GSLT.Compilation.Correctness.CertifiedReplay
import Mettapedia.GSLT.Compilation.Correctness.CertifiedDerivation

/-!
# One partition-module derivation through both readers

Replaying the original input yields the command's complete document and
the two separate declarations of each nonempty group. Each application
below reuses the same parse. No entry line or theory text is replaced.
-/

set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 1500000

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleGrammar Notation

def trees : Files Atom := ⟨[],tree⟩

theorem file_read (R : Reader) (t : String) (p : Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate.Certificate)
    (xs : Input) (root : Mettapedia.GSLT.Parsing.PresentationExprSemantics.CST) (a : Atom)
    (scan : R.scan t = some xs) (run : R.plan.replay xs p = some root)
    (projected : project R.grammar.action xs root = some a) :
    R.fileTrees ⟨[],t⟩ ⟨[],p⟩ = some ⟨[],a⟩ := by
  simp [Reader.fileTrees,Reader.trees,Reader.syntaxTree,scan,run,projected]

theorem parsed : reader.fileTrees files parse = some trees :=
  file_read reader text certificate tokens root tree scan_source replay projected

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem decoded : Owned.read tree = .ok commandFiles.main := by kernel_reflexivity

theorem ordinary_error : LbnfDecode.decodeDocument tree = .error "unexpected block BJudgments" := by
  kernel_reflexivity

end

theorem ordinary_refusal (policy : ApplicationPolicy) :
    reader.entry files policy parse = none :=
  blocked reader files parse parsed ordinary_error policy

theorem documents : Proofs.decode trees = some commandFiles := by
  simp [Proofs.decode,trees,decoded,Except.toOption]
  rfl

def request (name : String) : Request := some ([name],[])

theorem at_name (name : String) :
    read (request name) trees = allowed name := by
  rw [read,assemble,documents,Option.bind_some]
  rfl

def first (name : String) := (verify files (request name) parse).head?

theorem verified_head (input : Files String) (p : Reader.Parse) (q : Request)
    {t : Files Atom} (parsed : reader.fileTrees input p = some t) :
    (verify input q p).head?.map (·.entry) =
      (read q t).bind fun s => (installs direct s).head? := by
  unfold verify
  split <;> rename_i eq
  · rw [parsed] at eq
    contradiction
  obtain rfl := Option.some.inj (parsed.symm.trans eq)
  split <;> rename_i eq
  · rw [eq]; rfl
  · conv_rhs => rw [eq,Option.bind_some]
    rw [List.head?_map,Option.map_map]
    change Option.map Subtype.val (installs direct _).attach.head? = _
    rw [← List.head?_map,List.attach_map_subtype_val]

theorem first_entry (name : String) :
    (first name).map (·.entry) = statement name := by
  rw [first,verified_head _ _ _ parsed,at_name]
  rfl

def original := Pattern.apply "B" []
def sourceTerm := Pattern.apply "Return" [original]
def proof (i : Nat) := Witness.rule i [("x",original)] []

theorem firing (name : String) (ok : give name = some true) :
    ∃ a : ModuleAt files (request name), first name = some a ∧
      ∀ order, ScopedContexts.fires .presentation order (a.result .empty).program
        sourceTerm (proof 3) original := by
  unfold give at ok
  rw [← first_entry] at ok
  cases h : first name with
  | none => rw [h] at ok; contradiction
  | some a =>
    refine ⟨a,rfl,fun order => (a.firings .empty .presentation order _ _ _).mpr ?_⟩
    rw [h,Option.map_some,Option.map_some,Option.some.injEq,beq_iff_eq] at ok
    exact (checkStep_eq_some_iff .empty a.definition _).mp ok

theorem bag : give "BagEntry" = some true := (List.cons.inj collection_firings).1
theorem sets : give "SetEntry" = some true :=
  (List.cons.inj (List.cons.inj collection_firings).2).1
theorem vector : give "VectorEntry" = some true :=
  (List.cons.inj (List.cons.inj (List.cons.inj collection_firings).2).2).1

theorem bag_fires :
    ∃ a : ModuleAt files (request "BagEntry"), first "BagEntry" = some a ∧
      ∀ order, ScopedContexts.fires .presentation order (a.result .empty).program
        sourceTerm (proof 3) original :=
  firing "BagEntry" bag

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Partitions
