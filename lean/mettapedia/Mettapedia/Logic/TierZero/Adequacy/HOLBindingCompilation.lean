module

public import Mettapedia.Logic.TierZero.Adequacy.HOLBindingWire
public import Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport

public meta import Mettapedia.Logic.TierZero.Adequacy.HOLBindingWire
import all Mettapedia.Logic.TierZero.Adequacy.HOLBindingWire
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport
import all Mettapedia.Logic.TierZero.Adequacy.HOLGraphCertificateExport
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-! Compilation of an ordinary HOL primitive history into the shared-symbol
binding graph and reception through each active-frontier Tier-0 evaluator. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLBindingCompilation
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLBindingMetagraph (Arena Vertex Backend)
open HOLGraphCertificateExport (Image)

def instructions (key : String) (img : Image) : List HOLBindingGenesis.Input :=
  img.syntaxRows.map .syntaxRow ++ img.certificate.tables.map .table ++
    img.certificate.nodes.map (fun n => .event key 0 (.registered (.inference n)) [])

structure Publication where
  graph : HOLBindingWire.Graph
  root : Nat
  claim : Nat

def publish (key : String) (img : Image) : Publication :=
  ⟨HOLBindingWire.encode (instructions key img),img.certificate.root,img.certificate.claim⟩

def compile (key : String) (claim : Theorem) (cert : ProofSystem.Certificate) :=
  (HOLGraphCertificateExport.exportChecked claim cert).map (publish key)

/-- The active-frontier entry for graphs using registered commands. Historical
grant imports have their own receiving entry in HOLBindingWire. -/
def activeRow (key : String) : HOLBindingGenesis.Input → Option Vertex
  | .syntaxRow r => some (.syntaxRow r)
  | .table r => some (.table r)
  | .event k w (.registered e) _ => if k = key then some (.event w e) else none
  | .event _ _ (.grant ..) _ => none

def receive (key : String) (policy : AxiomPolicy) [DecidablePred policy] (b : Backend)
    (ctx : DefinitionAdapters.TheoryContext) (g : HOLBindingWire.Graph) := do
  let rows ← HOLBindingWire.decode g
  let tape ← rows.mapM (activeRow key)
  HOLBindingMetagraph.run policy b {} (ProofExecution.Registered.empty ctx) tape

private theorem loadSyntax (p : AxiomPolicy) [DecidablePred p] (b : Backend)
    (a : Arena) (s : ProofExecution.Registered.State) (xs : List HOLSyntaxArena.Row) (tail : List Vertex) :
    HOLBindingMetagraph.run p b a s (xs.map .syntaxRow ++ tail) = (do
      let cache ← HOLSyntaxArena.replayFrom a.syntaxNodes xs
      HOLBindingMetagraph.run p b {a with syntaxNodes := cache} s tail) := by
  induction xs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    cases h : HOLSyntaxArena.step a.syntaxNodes r <;>
      simp [HOLBindingMetagraph.run,HOLBindingMetagraph.decode,List.map_cons,HOLSyntaxArena.replayFrom,h,ih]

private theorem loadTables (p : AxiomPolicy) [DecidablePred p] (b : Backend)
    (a : Arena) (s : ProofExecution.Registered.State) (xs : List HOLGraphInference.TableRow) (tail : List Vertex) :
    HOLBindingMetagraph.run p b a s (xs.map .table ++ tail) = (do
      let db ← xs.foldlM (fun t r => r.apply a.syntaxNodes t) a.tables
      HOLBindingMetagraph.run p b {a with tables := db} s tail) := by
  induction xs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    cases h : r.apply a.syntaxNodes a.tables <;>
      simp [HOLBindingMetagraph.run,HOLBindingMetagraph.decode,List.map_cons,h,ih]

private def proofRow (n : HOLGraphInference.Node) : Vertex := .event 0 (.inference n)

private theorem loadProofs (p : AxiomPolicy) [DecidablePred p] (b : Backend)
    (a : Arena) (before : ProofExecution.Registered.State) (xs : List HOLGraphInference.Node) (w : a.frontier = 0) :
    HOLBindingMetagraph.run p b a before (xs.map proofRow) =
      (HOLGraphCertificateExport.runRegistered p b a.syntaxNodes a.tables before xs).map (a,·) := by
  obtain ⟨atoms,tables,frontier⟩ := a
  change frontier = 0 at w
  subst frontier
  induction xs generalizing before with
  | nil => rfl
  | cons n ns ih =>
    cases h : n.command? atoms tables before with
    | none => simp [proofRow,HOLBindingMetagraph.run,HOLBindingMetagraph.decode,HOLBindingMetagraph.Event.command?,
        h,HOLGraphCertificateExport.runRegistered,HOLGraphInference.stepRegistered]
    | some cmd =>
      cases f : HOLLightTransport.replayRegistered p b before [cmd] <;>
        simp [proofRow,HOLBindingMetagraph.run,HOLBindingMetagraph.decode,HOLBindingMetagraph.Event.command?,
          HOLBindingMetagraph.Event.nextFrontier,h,f,HOLGraphCertificateExport.runRegistered,HOLGraphInference.stepRegistered] at *
      apply ih

private theorem instruction_tape (key : String) (img : Image) :
    (instructions key img).mapM (activeRow key) = some
      (img.syntaxRows.map .syntaxRow ++ img.certificate.tables.map .table ++ img.certificate.nodes.map proofRow) := by
  simp [instructions,Function.comp_def,activeRow,List.mapM_append,List.mapM_map,← Option.pure_def]
  rfl

def source (p : AxiomPolicy) [DecidablePred p] (b : Backend)
    (ctx : DefinitionAdapters.TheoryContext) (img : Image) := do
  let atoms ← HOLSyntaxArena.replay img.syntaxRows
  let db ← HOLGraphInference.readTables atoms img.certificate.tables
  let after ← HOLGraphCertificateExport.runRegistered p b atoms db (ProofExecution.Registered.empty ctx) img.certificate.nodes
  return ((⟨atoms,db,0⟩ : Arena),after)

theorem publication_exact (key : String) (p : AxiomPolicy) [DecidablePred p] (b : Backend)
    (ctx : DefinitionAdapters.TheoryContext) (img : Image) :
    receive key p b ctx (publish key img).graph = source p b ctx img := by
  unfold receive publish
  rw [HOLBindingWire.decode_encode]
  change ((instructions key img).mapM (activeRow key)).bind _ = _
  rw [instruction_tape]
  change HOLBindingMetagraph.run p b {} (ProofExecution.Registered.empty ctx)
    ((img.syntaxRows.map Vertex.syntaxRow ++ img.certificate.tables.map Vertex.table) ++
      img.certificate.nodes.map proofRow) = _
  rw [List.append_assoc,loadSyntax]
  unfold source HOLSyntaxArena.replay
  cases h : HOLSyntaxArena.replayFrom #[] img.syntaxRows with
  | none => simp
  | some atoms =>
    simp only [bind,Option.bind_some,loadTables,HOLGraphInference.readTables]
    cases t : img.certificate.tables.foldlM (fun db r => r.apply atoms db) ({} : HOLGraphInference.Tables) with
    | none => simp
    | some db =>
      simpa [t,Option.map_eq_bind] using loadProofs p b (⟨atoms,db,0⟩ : Arena) (ProofExecution.Registered.empty ctx)
        img.certificate.nodes rfl

def check (key : String) (p : AxiomPolicy) [DecidablePred p] (b : Backend)
    (ctx : DefinitionAdapters.TheoryContext) (expected : Nat) (claim : Theorem) (packet : Publication) : Bool :=
  (receive key p b ctx packet.graph).any fun (a,s) =>
    (a.tables.theorems[packet.claim]?).any (fun submitted =>
      submitted.structuralSame claim && HOLSharedCertificate.rootMatches expected claim packet.root (some s))

private theorem check_publication (key : String) (p : AxiomPolicy) [DecidablePred p] (b : Backend)
    (ctx : DefinitionAdapters.TheoryContext) (i : Nat) (claim : Theorem) (img : Image) :
    check key p b ctx i claim (publish key img) = HOLGraphCertificateExport.registeredCheck p b ctx i claim img := by
  rw [check,publication_exact]
  unfold source HOLGraphCertificateExport.registeredCheck
  cases x : HOLSyntaxArena.replay img.syntaxRows with
  | none => rfl
  | some atoms =>
    cases t : HOLGraphInference.readTables atoms img.certificate.tables with
    | none => simp [t]
    | some db =>
      cases r : HOLGraphCertificateExport.runRegistered p b atoms db (ProofExecution.Registered.empty ctx) img.certificate.nodes <;>
        cases a : db.theorems[img.certificate.claim]? <;> simp [publish,t,r,a,HOLSharedCertificate.rootMatches]

theorem compiled_triangle (key : String) (p : AxiomPolicy) [DecidablePred p] (b : Backend)
    (ctx : DefinitionAdapters.TheoryContext) (root : Nat) (submitted claim : Theorem) (cert : ProofSystem.Certificate) :
    (compile key submitted cert).toOption.any (check key p b ctx root claim) =
      (submitted.structuralSame claim && HOLSharedCertificate.check p ctx b root claim (HOLSharedCertificate.encode cert)) := by
  rw [← HOLGraphCertificateExport.registered_triangle p b ctx root submitted claim cert]
  unfold compile
  cases h : HOLGraphCertificateExport.exportChecked submitted cert with
  | error => rfl
  | ok img => exact check_publication key p b ctx root claim img

#print axioms compiled_triangle
end Mettapedia.Logic.TierZero.Adequacy.HOLBindingCompilation

end
