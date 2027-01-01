module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseSerialization
public import Mettapedia.GSLT.Compilation.EvaluationGuardedRootEmission
import all Mettapedia.GSLT.Compilation.EvaluationGuardedRootEmission

/-! # Source coverage for the installed closed-step service

The service generator assigns distinct private names to the re-readable
schemas. Its guards are selected by the authored strategy and its producer
uses the same constructor inventory as the independent closure semantics.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Wire
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open EvaluationStructuralValues.NativeTable (Table)
open Physical (Header Op)
open ConstructorEquality.Wire (signature)
open Mettapedia.Data.List (option_mapM_exists option_mapM_forall₂)
open private arm_read from Mettapedia.GSLT.Compilation.EvaluationGuardedRootEmission

private theorem guard_member {l : LanguageDef.Source} {program : Program l} {links : List Header} {op : Op}
    (seen : op ∈ Physical.ops program links) {h : Header} (guard : op = .request h ∨ op = .miss h) : h ∈ links := by
  simp only [Physical.ops,List.mem_append,List.mem_map,List.mem_flatMap,List.mem_singleton] at seen
  rcases seen with ((link | closed) | ctor) | clause
  · obtain ⟨other,inside,reads⟩ := link
    simp only [List.mem_cons,List.not_mem_nil,or_false] at reads
    rcases guard with rfl | rfl <;> simpa using (by simpa using reads : h = other) ▸ inside
  · rcases guard with rfl | rfl <;> contradiction
  · obtain ⟨other,_,reads⟩ := ctor
    rcases reads with expand | ready
    · split at expand
      · cases expand
      · simp only [List.mem_singleton] at expand
        rcases guard with rfl | rfl <;> contradiction
    · rcases guard with rfl | rfl <;> contradiction
  · obtain ⟨a,_,same⟩ := clause
    rcases guard with rfl | rfl <;> contradiction

theorem body_of_member {l : LanguageDef.Source} (unique : (l.terms.map GrammarRule.label).Nodup)
    (program : Program l) (links : List Header) (included : links ⊆ Physical.headers l)
    {op : Op} (seen : op ∈ Physical.ops program links) :
    ∃ a, body op = some a ∧ ∀ name, decode l ⟨name,a⟩ = .ok op.schema := by
  apply body_decodes op
  intro h guard
  obtain ⟨fields,decl,_⟩ := header_signature unique (included (guard_member seen guard))
  exact ⟨fields,decl⟩

def numberRows (bodies : List Atom) (start : Nat := 0) : List NativeRule :=
  (bodies.zipIdx start).map fun (a,i) => ⟨"cek.raw.schema." ++ toString i,a⟩

private theorem numberRows_body (bodies : List Atom) (start : Nat) :
    (numberRows bodies start).map NativeRule.body = bodies := by
  simpa only [numberRows,List.map_map,Function.comp_def] using List.zipIdx_map_fst start bodies

private theorem numberRows_unique (bodies : List Atom) : ((numberRows bodies).map NativeRule.name).Nodup := by
  have names : (numberRows bodies).map NativeRule.name =
      (bodies.zipIdx.map Prod.snd).map (fun i => "cek.raw.schema." ++ toString i) := by
    simp only [numberRows,List.map_map,Function.comp_def]
  rw [names]
  apply (List.nodup_zipIdx_map_snd bodies).map
  intro i j same
  exact Nat.repr_injective ((String.append_right_inj "cek.raw.schema.").mp same)

private theorem decode_numberRows {l : LanguageDef.Source} {ops : List Op} {bodies : List Atom}
    (aligned : List.Forall₂ (fun op a => ∀ name, decode l ⟨name,a⟩ = .ok op.schema) ops bodies)
    (start : Nat) : (numberRows bodies start).mapM (decode l) = .ok (ops.map Op.schema) := by
  induction aligned generalizing start with
  | nil => rfl
  | cons reads _ ih =>
    simp only [numberRows,List.zipIdx_cons,List.map_cons,List.mapM_cons,reads,bind,Except.bind]
    have tail := ih (start+1)
    simp only [numberRows] at tail
    rw [tail]
    rfl

def withClosedService (p : EvaluationLocalWords.Program) (mode : String)
    (program : Program p.presentation) (table : Table) : Option Packet := do
  let links := linkedHeaders p mode
  guard (!links.isEmpty)
  let rows ← (Physical.ops program links).mapM body
  return ⟨table,links.map (fun h => missName h.label),numberRows rows⟩

theorem withClosedService_layout {p mode program table packet}
    (emitted : withClosedService p mode program table = some packet) :
    packet.table = table ∧ packet.guards = (linkedHeaders p mode).map (fun h => missName h.label) := by
  by_cases empty : linkedHeaders p mode = []
  · simp [withClosedService,guard,empty] at emitted
  · cases written : (Physical.ops program (linkedHeaders p mode)).mapM body with
    | none => simp [withClosedService,guard,empty,written] at emitted
    | some rows =>
      simp [withClosedService,guard,empty,written] at emitted
      cases emitted
      exact ⟨rfl,rfl⟩

private theorem decoded_bodies {l : LanguageDef.Source} {ops : List Op} {bodies : List Atom}
    (code : ops.mapM body = some bodies)
    (covered : ∀ op ∈ ops, ∃ a, body op = some a ∧ ∀ name, decode l ⟨name,a⟩ = .ok op.schema) :
    List.Forall₂ (fun op a => ∀ name, decode l ⟨name,a⟩ = .ok op.schema) ops bodies := by
  have pairs := option_mapM_forall₂ body ops bodies code
  clear code
  induction pairs with
  | nil => exact .nil
  | @cons op row ops bodies read _ ih =>
    obtain ⟨a,expected,decodes⟩ := covered op List.mem_cons_self
    exact .cons (Option.some.inj (expected.symm.trans read) ▸ decodes)
      (ih (fun q seen => covered q (List.mem_cons_of_mem _ seen)))

protected theorem compile_again {l : LanguageDef.Source} (program : Program l) : ClosedPremises.compile l = .ok program := by
  let readArm (r : RewriteRule) : Except String Arm :=
    match arm? r with
    | some a => .ok a
    | none => throw s!"{r.name}: expected a constructor rule with captured child inputs and a range-restricted result"
  have listed (arms : List Arm) : (arms.map Arm.rule).mapM readArm = .ok arms := by
    induction arms with
    | nil => rfl
    | cons hd tl ih => simp [List.mapM_cons,readArm,arm_read hd,ih,bind,Except.bind,pure,Except.pure]
  have read : l.rewrites.mapM readArm = .ok program.arms := program.inventory ▸ listed program.arms
  unfold ClosedPremises.compile
  change (l.rewrites.mapM readArm >>= _) = _
  rw [read]
  change (if ok : program.arms.map Arm.rule = l.rewrites then _ else _) = _
  rw [dite_eq_left program.inventory]
  cases program
  rfl
open Mettapedia.GSLT.Compilation.ClosedPremises.Wire (compile_again)

/-- Source data suffice to build a service that the public qualifier accepts.
Only the public theory name comes from the CEK table here. Installation
checks the table's continuations, guards and queries. -/
theorem withClosedService_coverage (p : EvaluationLocalWords.Program) (mode : String)
    (program : Program p.presentation) (table : Table) (usesService : linkedHeaders p mode ≠ []) :
    ∃ packet, withClosedService p mode program table = some packet ∧
      ∃ s, qualify p mode table.name packet = .ok s ∧
        s.physical = (Physical.ops program (linkedHeaders p mode)).map Op.schema := by
  let links := linkedHeaders p mode
  let ops := Physical.ops program links
  have included : links ⊆ Physical.headers p.presentation := fun _ h => List.mem_of_mem_filter h
  have unique := p.presentation.constructorLabels_nodup_of_validate_eq_nil p.source.1
  have covered {op} (seen : op ∈ ops) := body_of_member unique program links included seen
  obtain ⟨bodies,code⟩ := option_mapM_exists body ops (fun _ seen => by
    obtain ⟨a,rendered,_⟩ := covered seen
    exact ⟨a,rendered⟩)
  have agree : List.Forall₂ (fun op a => ∀ name, decode p.presentation ⟨name,a⟩ = .ok op.schema) ops bodies :=
    decoded_bodies code (fun _ seen => covered seen)
  let packet : Packet := ⟨table,links.map (fun h => missName h.label),numberRows bodies⟩
  let physical := ops.map Op.schema
  have nameOK : (packet.service.map NativeRule.name).Nodup := numberRows_unique bodies
  have bodyOK : (packet.service.map NativeRule.body).Perm bodies := (numberRows_body bodies 0) ▸ List.Perm.refl _
  have decoded : packet.service.mapM (decode p.presentation) = .ok physical := decode_numberRows agree 0
  have active : links.isEmpty = false := by simp [links,usesService]
  have correct : packet.guards.Perm (links.map fun h => missName h.label) ∧
      (packet.service.map NativeRule.name).Nodup ∧ (packet.service.map NativeRule.body).Perm bodies ∧
      physical.Perm (ops.map Op.schema) := ⟨.refl _,nameOK,bodyOK,.refl _⟩
  let checked : Service p mode packet := ⟨program,links,rfl,correct.1,bodies,code,bodyOK,physical,decoded,.refl _,nameOK⟩
  have code' : (Physical.ops program (linkedHeaders p mode)).mapM body = some bodies := code
  have generated : withClosedService p mode program table = some packet := by
    simp [withClosedService,usesService,guard,code',packet,links]
  refine ⟨packet,generated,checked,?_,rfl⟩
  have found := Option.attach_eq_some ((Physical.ops program (linkedHeaders p mode)).mapM body) ⟨bodies,code'⟩
  have active' : (linkedHeaders p mode).isEmpty = false := active
  have ok : packet.guards.Perm ((linkedHeaders p mode).map fun h => missName h.label) ∧
      (packet.service.map NativeRule.name).Nodup ∧ (packet.service.map NativeRule.body).Perm bodies ∧
      physical.Perm ((Physical.ops program (linkedHeaders p mode)).map Op.schema) := correct
  have key : table.name = packet.table.name := rfl
  simp [qualify,key,compile_again program,bind,Except.bind,pure,Except.pure,active',found,ok,checked]
  split
  · rename_i err reading
    rw [decoded] at reading
    contradiction
  · rename_i rows reading
    have same := Except.ok.inj (reading.symm.trans decoded)
    subst rows
    simp [physical,ops,links]

end Mettapedia.GSLT.Compilation.ClosedPremises.Wire
