module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordRawHelper
import all Mettapedia.GSLT.Compilation.EvaluationLocalWordRawHelper
public import Mettapedia.GSLT.Compilation.Uniform.RowReadback
import all Mettapedia.GSLT.Compilation.Uniform.RowReadback
import Std.Data.String.ToNat
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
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
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Multiset.Defs

/-! # Sound beta replies during interleaved raw execution

The controller can add a demand but cannot supply an answer or a helper
continuation. Every helper row at a finite physical round is explained by
a decoded firing from some finite pool of requests. This remains true when
other controller activations share the table. The conclusion applies to
raw replies on the public store, not just to an isolated helper invocation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.RawHelper
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax
open RuleSyntax.Presentation.Schematic (toTerm inst_toTerm)
open Uniform.DemandTransformation
open Mettapedia.GSLT.OpenEnded
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Publication (form Supported)
open Frames (substitute substitute_form)
open SetExecution (rounds Firing consequence)
open Payload (publicObject)
open RootRewritesOnTheStep (encode)
open Guest.Readback (Transfer PortKind)

private def seeds (requests : Multiset (Nat × Expr)) := (requests.map (fun q => demand q.1 q.2)).toFinset

private def facts (table : List Transfer) (reqs : Multiset (Nat × Expr)) :=
  SetStoreClosure.closure (Guest.Readback.consequence (table := table)) (seeds reqs)

private theorem facts_of {table : List Transfer} {pools more : Multiset (Nat × Expr)} (inc : ∀ q ∈ pools, q ∈ more) : facts table pools ⊆ facts table more := by
  refine (ChaoticIteration.isLeast_target _ (↑(seeds pools) : Set Expr)).2 ⟨?_,fun i => SetStoreClosure.closure_closed _ _ i⟩
  intro x hx
  obtain ⟨q,member,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  exact SetStoreClosure.seed_subset_closure _ _ (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨q,inc q member,rfl⟩))

private theorem common_pool {table : List Transfer} (xs : List Expr) (each : ∀ x ∈ xs, ∃ qs, x ∈ facts table qs) :
    ∃ qs, ∀ x ∈ xs, x ∈ facts table qs := by
  induction xs with
  | nil => exact ⟨0,fun _ h => nomatch h⟩
  | cons x xs ih =>
    obtain ⟨a,one⟩ := each x List.mem_cons_self
    obtain ⟨b,rest⟩ := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
    refine ⟨a+b,fun y hy => ?_⟩
    obtain rfl | later := List.mem_cons.mp hy
    · exact facts_of (fun _ h => Multiset.mem_add.mpr (.inl h)) one
    · exact facts_of (fun _ h => Multiset.mem_add.mpr (.inr h)) (rest _ later)

theorem source_of_mapM {A B : Type} {fn : A → Option B} {xs : List A} {ys : List B}
    (read : xs.mapM fn = some ys) {y} (member : y ∈ ys) : ∃ x ∈ xs, fn x = some y := by
  induction xs generalizing ys with
  | nil => cases read; cases member
  | cons a xs ih =>
    cases h : fn a with
    | none => simp [List.mapM_cons,h] at read
    | some b =>
      cases tail : xs.mapM fn with
      | none => simp [List.mapM_cons,h,tail] at read
      | some zs =>
        obtain rfl : b :: zs = ys := by simpa [List.mapM_cons,h,tail] using read
        obtain rfl | mem := List.mem_cons.mp member
        · exact ⟨a,List.mem_cons_self,h⟩
        · obtain ⟨v,m,ok⟩ := ih tail mem; exact ⟨v,List.mem_cons_of_mem _ m,ok⟩

private theorem dynamic_none (p : List Clause) {a} (dyn : Publication.dynamic a = true) : row p a = none := by
  unfold Publication.dynamic at dyn; split at dyn
  · obtain rfl | rfl := (by simpa using dyn : _ = _ ∨ _ = _)
    all_goals simp [row,Guest.Readback.portKind,show "w-run".splitOn "/" = ["w-run"] by decide_cbv,
      show "w-contract".splitOn "/" = ["w-contract"] by decide_cbv]
  · contradiction

private theorem request_of_literal (p : List Clause) {a v} (σ : String → Atom)
    (allowed : Frames.requestOnly p a = true) (known : row p (substitute σ a) = some v)
    (direct : ∀ k, a ≠ .var k) : ∃ r x, v = demand r x := by
  unfold Frames.requestOnly at allowed
  split at allowed
  · exact False.elim (direct _ rfl)
  · rename_i h xs
    change row p (substitute σ (form h xs)) = some v at known
    rw [substitute_form] at known
    cases kind : Guest.Readback.portKind p h with
    | none => simp [form,row,kind] at known
    | some k =>
      cases k <;> simp only [kind] at allowed <;> try contradiction
      simp only [form,row,kind,bind,Option.bind] at known
      unfold atKind at known
      split at known <;> try contradiction
      obtain ⟨r,_,end_⟩ := Option.bind_eq_some_iff.mp known
      obtain rfl := Option.some.inj end_
      exact ⟨_,_,rfl⟩
  · contradiction

theorem only_demand {p n text} (image : Frames.Inspected p n text) (prior : Set Atom)
    (clean : ∀ r ∈ prior, Supported prior r) (f : Firing image.rows) (ready : (↑(consequence f).read : Set Atom) ⊆ prior)
    (outside : Guest.Readback.helper f.command = false) {v} (known : row (Guest.program n) f.made = some v) :
    ∃ r x, v = demand r x := by
  obtain ⟨src,inside,σ,eq⟩ := f.present
  obtain ⟨c,parsed,admit⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp image.publication src inside)
  have allow := List.all_eq_true.mp image.writers src inside
  obtain rfl := Publication.parsed parsed
  have invariant : Guest.Readback.helper (substitute σ c.syntax) = Guest.Readback.helper c.syntax := by
    cases c <;> simp only [Publication.Cmd.syntax,substitute_form,Frames.substitute_symbol,List.map_cons,List.map_nil] <;> rfl
  have negative := invariant ▸ (eq.symm ▸ outside : Guest.Readback.helper (substitute σ c.syntax) = false)
  simp only [negative,Bool.false_or,parsed,Option.any_some] at allow
  have instr := f.instruction
  rw [←eq] at instr
  obtain ⟨ins,out⟩ := Publication.ground_ports c σ instr
  rw [out] at known
  by_cases indirectCase : ∃ name, c.output = .var name
  · obtain ⟨name,indirect⟩ := indirectCase
    have continuation : Publication.continuation c.reads c.output = true := by
      simpa [Publication.admissible,indirect,Publication.view] using admit
    have dyn := Publication.continued σ (prior := prior) (fun r mem => clean _ (ready (by
      change substitute σ r ∈ f.reads.toFinset
      rw [ins]; exact List.mem_toFinset.mpr (List.mem_map_of_mem mem)))) continuation
    rw [dynamic_none _ dyn] at known; contradiction
  · exact request_of_literal _ σ allow known (fun k eq => indirectCase ⟨k,eq⟩)

/-- The initial auxiliary facts may be requests. Replies and intermediate
stages require a firing of the program. -/
def RequestSeeds (n : Beta.Names) (seed : Finset Atom) :=
  ∀ a ∈ seed, ∀ v, row (Guest.program n) a = some v → ∃ r x, v = demand r x

private theorem requested_fact (tab : List Transfer) (r : Nat) (x : Expr) :
    ∃ qs, demand r x ∈ facts tab qs :=
  ⟨{(r,x)},SetStoreClosure.seed_subset_closure _ _ (by simp [seeds])⟩

private theorem all_explained {p n text tab} (image : Frames.Inspected p n text)
    (decoded : Guest.Readback.read n image.rows = some tab) (seed : Finset Atom)
    (valid : ∀ r ∈ seed, Supported (seed : Set Atom) r) (requests : RequestSeeds n seed)
    (k : Nat) : ∀ r ∈ rounds (consequence (code := image.rows)) seed k, ∀ v, row (Guest.program n) r = some v →
      ∃ pool, v ∈ facts tab pool := by
  induction k with
  | zero =>
    intro r loaded v projected
    obtain ⟨id,x,rfl⟩ := requests r loaded v projected
    exact requested_fact tab id x
  | succ k ih =>
    let prior := rounds (consequence (code := image.rows)) seed k
    have clean : ∀ r ∈ prior, Supported prior r := by
      cases k with
      | zero => exact valid
      | succ j => exact fun r found => Publication.supported_mono (fun _ h => Or.inl h) (Publication.next_supported image.publication seed valid j r found)
    rintro r (old | ⟨f,ready,made⟩) v projected
    · exact ih r old v projected
    obtain rfl : r = f.made := Finset.mem_singleton.mp made
    cases h : Guest.Readback.helper f.command with
    | false =>
      obtain ⟨id,x,rfl⟩ := only_demand image prior clean f ready h projected
      exact requested_fact tab id x
    | true =>
      obtain ⟨g,ins,outs⟩ := firing image decoded f h
      have all (v : Expr) (member : v ∈ g.read) : ∃ pool, v ∈ facts tab pool := by
        obtain ⟨a,port,hit⟩ := source_of_mapM ins member
        exact ih a (ready (List.mem_toFinset.mpr port)) v hit
      obtain ⟨pool,together⟩ := common_pool g.read all
      have write : [v] = g.write := by simpa [List.mapM_cons,projected] using outs
      exact ⟨pool,SetStoreClosure.closure_closed _ _ g ⟨fun _ h => together _ (List.mem_toFinset.mp h),
        by change v ∈ g.write.toFinset; simp [←write]⟩⟩

theorem projected_reply {mode text} (image : Frames.CheckedReading mode text) (seed : Finset Atom)
    (valid : ∀ a ∈ seed, Supported (seed : Set Atom) a)
    (requests : RequestSeeds (SestoftAgreement.names image.functionLast) seed) (t : Pattern) (value : Atom) (k : Nat)
    (seen : RootExecution.answer (publicObject t) value ∈ rounds (consequence (code := image.installed.rows)) seed k) :
    ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ project value = encode v.eraseBinderMetadata := by
  obtain ⟨tab,parsed,meaning⟩ := SetExecution.checked_beta image
  have arrived : row (Guest.program (SestoftAgreement.names image.functionLast)) (RootExecution.answer (publicObject t) value) =
      some (answer Guest.relation (encode t.eraseBinderMetadata) (project value)) := by
    simp [RootExecution.answer,form,row,Guest.Readback.portKind,atKind,Guest.Readback.relationId,project_public,Guest.relation]
  obtain ⟨pool,explained⟩ := all_explained image.installed parsed seed valid requests k _ seen _ arrived
  let q := (Guest.relation,encode t.eraseBinderMetadata)
  have padded : _ ∈ facts tab (q ::ₘ pool) := facts_of (fun x mem => Multiset.mem_cons_of_mem mem) explained
  exact (meaning (q ::ₘ pool) t (project value) (Multiset.mem_cons_self ..)).mp padded

theorem raw_reply {mode text} (image : Frames.CheckedReading mode text) (loaded t : Pattern) (fuel : Nat)
    (value : Atom) (k : Nat) :
    let start := form "w-eval" [PortRules.str mode.key,publicObject loaded,.symbol "halt",Payload.nat fuel,.symbol "nil"]
    RootExecution.answer (publicObject t) value ∈ rounds (consequence (code := image.installed.rows)) {start} k →
      ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ project value = encode v.eraseBinderMetadata := by
  intro start seen
  have noSeed : ∀ a ∈ ({start} : Finset Atom), row (Guest.program (SestoftAgreement.names image.functionLast)) a = none := by
    intro a held; obtain rfl := Finset.mem_singleton.mp held
    simp [start,form,row,Guest.Readback.portKind,show "w-eval".splitOn "/" = ["w-eval"] by decide_cbv]
  have valid : ∀ a ∈ ({start} : Finset Atom), Supported (↑({start} : Finset Atom) : Set Atom) a := by
    intro a member; obtain rfl := Finset.mem_singleton.mp member; trivial
  apply projected_reply image {start} valid _ t value k seen
  intro a mem v projected; rw [noSeed a mem] at projected; contradiction

theorem canonical_reply {mode text} (image : Frames.CheckedReading mode text) (loaded t u : Pattern) (fuel k : Nat) :
    let start := form "w-eval" [PortRules.str mode.key,publicObject loaded,.symbol "halt",Payload.nat fuel,.symbol "nil"]
    RootExecution.answer (publicObject t) (publicObject u) ∈ rounds (consequence (code := image.installed.rows)) {start} k →
      ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ publicObject u = publicObject v := by
  intro _ found
  obtain ⟨w,v,atRoot,same⟩ := raw_reply image loaded t fuel (publicObject u) k found
  rw [project_public] at same
  exact ⟨w,v,atRoot,(Payload.public_eq_iff ..).mpr (RootRewritesOnTheStep.encode_injective same)⟩

/-- The algebraic projection can identify distinct physical atoms. Check the
original atom against the recovered object, including its binder displays. -/
def readObject (a : Atom) : Option Pattern := do
  let t ← Uniform.RowReadback.readPattern (project a)
  if Payload.raw t = a then return t else none

theorem readObject_iff (a : Atom) (t : Pattern) : readObject a = some t ↔ a = Payload.raw t := by
  constructor
  · intro eq
    unfold readObject at eq
    cases decoded : Uniform.RowReadback.readPattern (project a) with
    | none => simp [decoded] at eq
    | some u =>
      simp only [decoded,bind,Option.bind_some] at eq
      split at eq
      · rename_i same; obtain rfl := Option.some.inj eq; exact same.symm
      · contradiction
  · rintro rfl
    simp [readObject,project_raw,Uniform.RowReadback.readPattern_encode]

/-- At every reachable reply to a public redex, physical shape is the exact
remaining condition for the projected reduct to agree on the wire. The
shape test inspects the output without needing the source subject. -/
theorem wire_reply_iff {mode text} (image : Frames.CheckedReading mode text) (loaded t : Pattern)
    (budget round : Nat) (value : Atom) :
    let start := form "w-eval" [PortRules.str mode.key,publicObject loaded,.symbol "halt",Payload.nat budget,.symbol "nil"]
    RootExecution.answer (publicObject t) value ∈ rounds (consequence (code := image.installed.rows)) {start} round →
      ((readObject value).isSome = true ↔ ∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ value = publicObject v) := by
  intro _ seen
  constructor
  · intro well
    obtain ⟨u,parse⟩ := Option.isSome_iff_exists.mp well
    obtain rfl := (readObject_iff ..).mp parse
    obtain ⟨w,v,atRoot,same⟩ := raw_reply image loaded t budget _ round seen
    rw [project_raw] at same
    exact ⟨w,v,atRoot,congrArg Payload.raw (RootRewritesOnTheStep.encode_injective same)⟩
  · rintro ⟨_,v,_,rfl⟩
    exact Option.isSome_iff_exists.mpr ⟨v.eraseBinderMetadata,(readObject_iff ..).mpr rfl⟩

/-- An empty list in the index of a bound variable decodes to the same
algebraic numeral as zero, but is outside the physical object grammar. -/
theorem malformed_index :
    let bad := form "bv" [.symbol "nil"]
    project bad = project (Payload.raw (.bvar 0)) ∧ readObject bad = none ∧
      readObject (Payload.raw (.bvar 0)) = some (.bvar 0) := by
  intro bad
  have wrong : Guest.Readback.dataTerm bad = some (toTerm (encode (.bvar 0))) := by decide_cbv
  have proj := data_ground wrong Atom.var
  rw [id_sub,inst_toTerm] at proj
  refine ⟨proj.trans (project_raw _).symm,?_,(readObject_iff ..).mpr rfl⟩
  simp only [readObject,proj,Uniform.RowReadback.readPattern_encode,bind,Option.bind_some]
  rfl

/-- A transaction enabled during a public evaluation consumes only an
answer to its own subject. Its reduct projects to a source successor and the
next raw state records the old subject, decreases the budget and keeps the
same strategy and stack. The answer may have been produced for an earlier
request in the same store. -/
theorem committed_root {mode text} (image : Frames.CheckedReading mode text) (loaded t : Pattern)
    (budget round : Nat) (m stack remaining hist subject value out : Atom) :
    let start := form "w-eval" [PortRules.str mode.key,publicObject loaded,.symbol "halt",Payload.nat budget,.symbol "nil"]
    let reads := [RootExecution.request m (publicObject t) stack (form "s" [remaining]) hist,RootExecution.answer subject value]
    (∃ f : Firing image.installed.rows, f.command = (Publication.Cmd.transfer "words.contract" reads out).syntax ∧
      f.reads = reads ∧ f.made = out ∧ (↑(consequence f).read : Set Atom) ⊆ rounds (consequence (code := image.installed.rows)) {start} round) →
      subject = publicObject t ∧ (∃ w v, (w,v) ∈ image.source.program.interface.roots t ∧ project value = encode v.eraseBinderMetadata) ∧
      out = RootExecution.eval m value stack remaining (PortRules.cons (publicObject t) hist) := by
  intro start reads
  rintro ⟨f,command,ins,made,ready⟩
  obtain ⟨eq,next,_⟩ := (RootExecution.commit_iff image.installed m (publicObject t) stack remaining hist subject value out).mp
    ⟨f,command,ins,made⟩
  refine ⟨eq,raw_reply image loaded t budget value round (ready ?_),next⟩
  change RootExecution.answer (publicObject t) value ∈ f.reads.toFinset
  simp [ins,reads,eq]

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.RawHelper
