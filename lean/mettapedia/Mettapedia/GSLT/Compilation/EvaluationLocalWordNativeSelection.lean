module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordNativeControl

/-! # Realizing a source selection on the interleaved raw store

Following a completed miss or testing a sibling may pass several physical
rows before the next field, return or root request is exposed. Every source
selection on an admitted lambda term supplies that physical state. A child
retains a concrete saved site, which will restore its parent on return.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeControl
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (isGroundAtom)
open Control.Sestoft
open Control.LocalStrategy (Place Offer Offers Item Word HeadTest)
open SestoftAgreement (Laws names appPorts lamPorts)
open Sites (Site word log)
open Payload (publicObject nat)
open PortRules (str cons state)
open Publication (form)
open RootExecution (request eval)
variable {p : Program} {layout : Bool} {text : String}

private theorem selected_name {h ps args field x} (decl : Control.AuthoredEvaluation.Named.parameters p.presentation h = .ok ps)
    (read : p.interface.locate (.apply h args) field = some x) : field ∈ ps.map TermParam.bodyName := by
  cases key : Control.LocalStrategy.namedSlot ps field with
  | none =>
    simp [Program.interface,Program.strategies,Strategies.interface,place,decl,bind,Except.toOption,Option.bind,key] at read
  | some i => exact (Sites.slot_name key) ▸ List.mem_map_of_mem (List.get_mem ps i)

theorem typed_field (law : Laws p layout) {t field x} (term : Term layout t) (read : p.interface.locate t field = some x) :
    Term layout x.child ∧ ∀ v, Term layout v → Term layout (x.put v) := by
  cases term with
  | free | bound => contradiction
  | ok => rw [Sites.empty_locate] at read; contradiction
  | abs d bt =>
    have name := selected_name (p := p) law.bodyField read
    obtain rfl : field = "body" := List.mem_singleton.mp name
    rw [law.bodyPlace] at read
    obtain rfl := Option.some.inj read
    exact ⟨bt,fun _ typed => .abs d typed⟩
  | @apply f a ft at_ =>
    have name := selected_name (p := p) law.functionFields read
    have choices : field = "function" ∨ field = "argument" := by
      cases layout
      · change field ∈ ["function","argument"] at name; simpa using name
      · change field ∈ ["argument","function"] at name; simpa [or_comm] using name
    obtain rfl | rfl := choices
    · rw [law.funPlace] at read; obtain rfl := Option.some.inj read
      exact ⟨ft,fun _ typed => .apply typed at_⟩
    · rw [law.argPlace] at read; obtain rfl := Option.some.inj read
      exact ⟨at_,fun _ typed => .apply ft typed⟩

private theorem tested (image : Frames.Inspected p (names layout) text) (law : Laws p layout) (seed : Finset Atom)
    (m : String) {t : Pattern} (well : Term layout t) (g : HeadTest String) (key : String) (sub : Option String)
    (tail : Word) (k : Atom) (kg : isGroundAtom k = true) (fuel : Nat) (hist : List Pattern) (flag : Bool)
    (probe : Control.LocalStrategy.test p.interface t g = some flag)
    (input : work m t (.guarded g key sub :: tail) k fuel hist ∈ Table image.rows seed) :
    work m t (if flag then .field key sub :: tail else tail) k fuel hist ∈ Table image.rows seed := by
  obtain ⟨x,look,sense⟩ := Option.map_eq_some_iff.mp probe
  obtain ⟨site,parent,testField,child,_⟩ := Sites.lambda_site law well look
  have childTerm : Term layout site.child := child ▸ (typed_field law well look).1
  obtain ⟨_,path⟩ := Guards.site_guard image site childTerm m key g.head sub g.positive tail k kg fuel hist (fun _ => Table image.rows seed) 0
  rw [←parent] at input ⊢
  have exactInput : _ := input
  change state (str m) (publicObject site.parent) _ k (nat fuel) (log hist) ∈ _ at exactInput
  have eqFlag : (p.interface.hasHead site.child g.head == g.positive) = flag := by simpa [child] using sense
  have wire : word m (.guarded g key sub :: tail) = cons (form "w-guard" [Guards.polarity g.positive,str g.field,str g.head,
      Inventory.instruction m (.field key sub)]) (word m tail) := rfl
  rw [wire] at exactInput
  have hit := chain path (by simpa only [testField] using exactInput)
  by_cases same : p.interface.hasHead site.child g.head = g.positive
  · have active : flag = true := by simpa [same,eq_comm] using eqFlag
    simp only [same, ↓reduceIte] at hit; rw [active]; exact hit
  · have inactive : flag = false := by simpa [beq_eq_false_iff_ne.mpr same,eq_comm] using eqFlag
    simp only [same, ↓reduceIte] at hit; rw [inactive]; exact hit

inductive Exposed (p : Program) (table : Set Atom) (m : String) (t : Pattern) (k : Atom) (fuel : Nat) (hist : List Pattern) :
    Offer Pattern String String Witness → Prop where
  | returned (yes : ret (publicObject t) k (nat fuel) (log hist) ∈ table) : Exposed p table m t k fuel hist .value
  | requested {e es} (frontier : p.interface.roots t = e :: es) (yes : request (str m) (publicObject t) k (nat fuel) (log hist) ∈ table) :
      Exposed p table m t k fuel hist (.root e es)
  | child {sub x rest} (site : Site p) (parent : site.parent = t) (child : site.child = x.child)
      (put : site.put = x.put)
      (yes : eval (str sub) (publicObject x.child) (site.saved m rest k) (nat fuel) (log hist) ∈ table) :
      Exposed p table m t k fuel hist (.child sub x rest)
  | stuck : Exposed p table m t k fuel hist .stuck
  | pending : Exposed p table m t k fuel hist .pending

private theorem visit (image : Frames.Inspected p (names layout) text) (law : Laws p layout) (seed : Finset Atom)
    (m : String) {t : Pattern} (well : Term layout t) {key sub x} (tail : Word) (found : p.interface.locate t key = some x)
    (k : Atom) (kg : isGroundAtom k = true) (fuel : Nat) (hist : List Pattern)
    (input : work m t (.field key sub :: tail) k fuel hist ∈ Table image.rows seed) :
    Exposed p (Table image.rows seed) m t k fuel hist (.child (sub.getD m) x tail) := by
  obtain ⟨site,parent,field,child,put⟩ := Sites.lambda_site law well found
  refine .child site parent child put ?_
  have step := (Sites.Site.push_iff image site m (sub.getD m) tail k kg fuel hist _).mpr rfl
  rw [←parent,←field] at input
  rw [←child]
  exact unary step input

theorem expose (image : Frames.Inspected p (names layout) text) (law : Laws p layout) (seed : Finset Atom)
    {m t items o} (well : Term layout t) (choice : Offers p.interface m t items o) (k : Atom) (kg : isGroundAtom k = true)
    (fuel : Nat) (hist : List Pattern) (input : work m t items k fuel hist ∈ Table image.rows seed) :
    Exposed p (Table image.rows seed) m t k fuel hist o := by
  induction choice with
  | value => exact .returned (finish image seed m t k kg fuel hist input)
  | stuck | missing | guardFieldMissing | guardMissing => exact .stuck
  | wait => exact .pending
  | child found => exact visit image law seed m well _ found k kg fuel hist input
  | guardHit yes found => exact visit image law seed m well _ found k kg fuel hist (tested image law seed m well _ _ _ _ k kg fuel hist true yes input)
  | guardSkip no _ ih => exact ih (tested image law seed m well _ _ _ _ k kg fuel hist false no input)
  | fire yes => exact .requested yes (rootHit image law seed m well _ k kg fuel hist yes input)
  | pass empty _ _ ih => exact ih (rootMiss image law seed m well _ k kg fuel hist empty input)

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.NativeControl
