module

public import Mettapedia.GSLT.Compilation.EvaluationGuardedFrames
public import Mettapedia.GSLT.Compilation.EvaluationSourceTraversal

public import Mettapedia.GSLT.Compilation.EvaluationConstructorEqualityWire
public import Mettapedia.GSLT.Compilation.EvaluationSourceEntries
public import Mettapedia.GSLT.Compilation.EvaluationSourceReturns
import all Mettapedia.GSLT.Compilation.EvaluationGuardedFrames
import all Mettapedia.GSLT.Compilation.EvaluationSourceTraversal
import all Mettapedia.GSLT.Compilation.EvaluationConstructorEqualityWire
import all Mettapedia.GSLT.Compilation.EvaluationSourceEntries
import all Mettapedia.GSLT.Compilation.EvaluationSourceReturns
@[expose] public section

/-! # The source of a readable guarded continuation

A declared visit saves the siblings of a sorted term and the remaining
constructor word. Every stack built from those visits has an exact wire
readback. The source signature fixes the sort at each end of a frame.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames
open Mettapedia.OSLF.MeTTaIL Syntax
open EvaluationMachineLowering
open EvaluationStructuralValues
open ConstructorEquality (Object Objects)
open ConstructorEquality.Wire (signature ordinarySort known)
open Control.AuthoredEvaluation.Named (parameters)
open private ordinary_fields from Mettapedia.GSLT.Compilation.EvaluationConstructorEqualityWire
open EvaluationMachineLowering.SourceInventory (reduce_ne_eval reduce_ne_ret)

private abbrev Program := EvaluationLocalWords.Program

private theorem exactSingleton {α : Type} {xs : List α} {x : α}
    (distinct : xs.Nodup) (member : x ∈ xs) (only : ∀ y ∈ xs, y = x) : xs = [x] := by
  cases xs with
  | nil => cases member
  | cons y ys =>
    obtain rfl := only y List.mem_cons_self
    cases ys with
    | nil => rfl
    | cons z zs =>
      have equal := only z (List.mem_cons_of_mem _ List.mem_cons_self)
      exact False.elim ((List.nodup_cons.mp distinct).1 (equal ▸ List.mem_cons_self))

private theorem names_unique (p : EvaluationLocalWords.Program) :
    (p.presentation.terms.map GrammarRule.label).Nodup :=
  LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil p.presentation p.source.1

protected theorem declared_row {p : EvaluationLocalWords.Program} {g : GrammarRule} (member : g ∈ p.presentation.terms) :
    p.presentation.terms.filter (fun row => row.label == g.label) = [g] :=
  exactSingleton
    ((List.Nodup.of_map GrammarRule.label (names_unique p)).filter _)
    (List.mem_filter.mpr ⟨member,by simp⟩)
    (fun row h => by
      obtain ⟨within,name⟩ := List.mem_filter.mp h
      exact List.inj_on_of_nodup_map (names_unique p) within member (eq_of_beq name))

open ClosedPremises.Reference.Frames (declared_row)

protected theorem parameters_of {p : EvaluationLocalWords.Program} {g : GrammarRule} (member : g ∈ p.presentation.terms) :
    parameters p.presentation g.label = .ok g.params := by
  simp [parameters,declared_row member]

protected theorem signature_decl {p : EvaluationLocalWords.Program} {head sort fields}
    (decl : signature p.presentation head = some (sort,fields)) :
    ∃ g ∈ p.presentation.terms,
      g.label = head ∧ g.category = sort ∧ g.params.mapM ordinarySort = some fields := by
  have row := (List.mem_filter.mp (known decl)).1
  obtain ⟨g,member,built⟩ := List.mem_filterMap.mp row
  obtain ⟨ss,sorts,same⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨label,category,fieldSorts⟩ : g.label = head ∧ g.category = sort ∧ ss = fields := by
    simpa using same
  exact ⟨g,member,label,category,fieldSorts ▸ sorts⟩

open ClosedPremises.Reference.Frames (parameters_of signature_decl)

private theorem exact_key {p : EvaluationLocalWords.Program} {mode : String} {g : GrammarRule}
    (member : g ∈ p.presentation.terms) (plan : Plan p mode g.label) {j : Nat}
    (within : j < plan.visits.length) :
    frameKeys p mode (NativeTable.layout.frame g.label j) = [(g.label,g.category,j)] := by
  let tag := NativeTable.layout.frame g.label j
  let keys := fun (row : GrammarRule) (xs : List String) =>
    ((List.range xs.length).filter (fun i => NativeTable.layout.frame row.label i == tag)).map
      (fun i => (row.label,row.category,i))
  let rows := fun row : GrammarRule => (readPlan p mode row.label).toOption.elim [] (fun q => keys row q.visits)
  have key_of {row item} (inside : item ∈ rows row) :
      item.1 = row.label ∧ NativeTable.layout.frame row.label item.2.2 = tag := by
    unfold rows at inside
    cases read : readPlan p mode row.label with
    | error _ => simp [read,Except.toOption] at inside
    | ok q =>
      have mem : item ∈ keys row q.visits := by simpa [read,Except.toOption] using inside
      obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp mem
      exact ⟨rfl,eq_of_beq (List.mem_filter.mp inRange).2⟩
  have indices : (List.range plan.visits.length).filter (fun i => NativeTable.layout.frame g.label i == tag) = [j] := by
    apply exactSingleton ((List.nodup_range).filter _) (List.mem_filter.mpr ⟨List.mem_range.mpr within,by simp [tag]⟩)
    intro i found
    exact (SourceInventory.frame_injective NativeTable.layout (eq_of_beq (List.mem_filter.mp found).2)).2
  have same : rows g = [(g.label,g.category,j)] := by
    simp [rows,plan.read,Except.toOption,keys,indices]
  have all : frameKeys p mode tag = p.presentation.terms.flatMap rows := by
    unfold frameKeys
    apply List.flatMap_congr
    intro row _
    cases read : readPlan p mode row.label <;> simp [read,rows,keys,Except.toOption]
  have levels : p.presentation.terms.flatMap rows =
      (p.presentation.terms.filter (fun row => row.label == g.label)).flatMap rows := by
    have trim (xs : List GrammarRule) :
        xs.flatMap rows = xs.flatMap (fun row => if row.label == g.label then rows row else []) := by
      apply List.flatMap_congr
      intro row _
      by_cases eq : row.label = g.label
      · simp [eq]
      · suffices rows row = [] by simp [eq,this]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro item found
        exact eq (SourceInventory.frame_injective NativeTable.layout (key_of found).2).1
    rw [trim p.presentation.terms]
    generalize p.presentation.terms = xs
    induction xs with
    | nil => rfl
    | cons row rest ih =>
      cases equal : row.label == g.label with
      | false => simp only [List.flatMap_cons,List.filter_cons,equal,Bool.false_eq_true,ite_false,List.nil_append,ih]
      | true => simp only [List.flatMap_cons,List.filter_cons,equal,ite_true,ih]
  rw [all,levels,declared_row member,List.flatMap_singleton,same]

private theorem splitObjects {sig fields left right child}
    (typed : Objects sig fields (left ++ child :: right)) :
    ∃ before hole after, fields = before ++ hole :: after ∧ before.length = left.length ∧
      Objects sig before left ∧ Object sig hole child ∧ Objects sig after right := by
  induction left generalizing fields with
  | nil =>
    cases typed with
    | cons h t => exact ⟨[],_,_,rfl,rfl,.nil,h,t⟩
  | cons x xs ih =>
    cases typed with
    | cons h t =>
      obtain ⟨before,hole,after,rfl,length,bs,obj,as⟩ := ih t
      exact ⟨_::before,hole,after,rfl,by simp [length],.cons h bs,obj,as⟩

protected theorem port_in_signature {p : EvaluationLocalWords.Program} {g : GrammarRule} (member : g ∈ p.presentation.terms)
    {field : String} (port : Port p g.label field) {fields : List String}
    (decl : signature p.presentation g.label = some (g.category,fields)) :
    fields[port.index.val]? = some port.sort ∧ fields.length = port.parameters_.length := by
  have params := Except.ok.inj (port.declared.symm.trans (parameters_of member))
  obtain ⟨row,present,eq,_,read⟩ := signature_decl decl
  obtain rfl := List.inj_on_of_nodup_map (names_unique p) present member eq
  obtain ⟨_,fields_eq⟩ := ordinary_fields row.params fields read
  rw [←fields_eq,←params,List.getElem?_map,List.getElem?_eq_getElem port.index.isLt,port.simple]
  exact ⟨rfl,by simp⟩

open ClosedPremises.Reference.Frames (port_in_signature)

private theorem frameSorted {p : EvaluationLocalWords.Program} {g : GrammarRule} (member : g ∈ p.presentation.terms)
    {mode field : String} {j : Nat} {left right : List Pattern} {child : Pattern}
    (plan : Plan p mode g.label) (port : Port p g.label field) (position : left.length = port.index.val)
    (typed : Object (signature p.presentation) g.category (.apply g.label (left ++ child :: right))) :
    (⟨g.label,j,port.sort,g.category,left,right,plan.suffix (j+1)⟩ : Saved).wellSorted
      (signature p.presentation) = true ∧
    left.length + right.length + 1 = port.parameters_.length := by
  cases typed with
  | @app _ _ fields _ sig children =>
    obtain ⟨slot,width⟩ := port_in_signature member port sig
    have from_port : fields[left.length]? = some port.sort := by rwa [position]
    have arity := children.length
    obtain ⟨before,hole,after,rfl,length,ps,_,ss⟩ := splitObjects children
    have preceding : (before ++ hole :: after).take left.length = before := by rw [←length]; simp
    have succeeding : (before ++ hole :: after).drop (left.length+1) = after := by
      rw [←length,List.drop_append]
      simp
    constructor
    · simp [Saved.wellSorted,sig,from_port,preceding,succeeding,(ConstructorEquality.objectsAt_iff ..).mpr ps,
        (ConstructorEquality.objectsAt_iff ..).mpr ss]
    · simp at width arity ⊢
      omega

private theorem frame_read {p : EvaluationLocalWords.Program} {g : GrammarRule} (member : g ∈ p.presentation.terms)
    {mode field : String} {j : Nat} {left right : List Pattern} {child : Pattern}
    (plan : Plan p mode g.label) (visit : plan.visits[j]? = some field)
    (port : Port p g.label field) (position : left.length = port.index.val)
    (typed : Object (signature p.presentation) g.category (.apply g.label (left ++ child :: right))) :
    frame p plan j g.category (left ++ right) =
      .ok ⟨g.label,j,port.sort,g.category,left,right,plan.suffix (j+1)⟩ := by
  have ⟨sorted,length⟩ := frameSorted (j := j) member plan port position typed
  have before : (left ++ right).take port.index.val = left := by rw [←position]; simp
  have after_ : (left ++ right).drop port.index.val = right := by rw [←position]; simp
  simp [frame,visit,port.read,bind,Except.bind,length,before,after_,sorted,pure,Except.pure]

inductive Saved.Typed (p : EvaluationLocalWords.Program) (mode : String) : Saved → Prop where
  | suspend {g : GrammarRule} (member : g ∈ p.presentation.terms)
      (plan : Plan p mode g.label) {j : Nat} {field : String}
      (visit : plan.visits[j]? = some field) (port : Port p g.label field)
      {left right : List Pattern} {child : Pattern} (position : left.length = port.index.val)
      (typed : Object (signature p.presentation) g.category (.apply g.label (left ++ child :: right))) :
      Saved.Typed p mode ⟨g.label,j,port.sort,g.category,left,right,plan.suffix (j+1)⟩

theorem Saved.Typed.put {p mode f} (frame : Saved.Typed p mode f) {v : Pattern}
    (value : Object (signature p.presentation) f.portSort v) :
    Object (signature p.presentation) f.parentSort (f.put v) := by
  cases frame with
  | suspend member plan _ port position typed =>
    exact Saved.put_sorted _ (frameSorted member plan port position typed).1 value

theorem Saved.Typed.read {p mode f} (typed : Saved.Typed p mode f) (root : String) {rest : List Saved} {wire : Pattern}
    (outer : readStack p mode root f.parentSort wire = .ok rest) :
    readStack p mode root f.portSort (f.wire wire) = .ok (f :: rest) := by
  cases typed with
  | @suspend g member plan j field visit port left right child position typed =>
    let tag := NativeTable.layout.frame g.label j
    have key := exact_key member plan (List.getElem?_eq_some_iff.mp visit).1
    have separate : tag ≠ NativeTable.layout.halt root :=
      SourceInventory.frame_ne_halt NativeTable.layout g.label j root
    have payload : ((left ++ right) ++ [wire]).reverse = wire :: (left ++ right).reverse := by simp
    have read := frame_read member plan visit port position typed
    rw [Saved.wire,packFrame,readStack.eq_def]
    simp [tag,separate,key,plan.read,bind,Except.bind,pure,Except.pure]
    split
    · rename_i h
      rw [payload] at h
      contradiction
    · rename_i restWire siblings h
      rw [payload] at h
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      simp [read,outer]

inductive TypedStack (p : EvaluationLocalWords.Program) (mode root : String) : String → List Saved → Prop where
  | halt : TypedStack p mode root root []
  | push {f rest} (frame : Saved.Typed p mode f) (outer : TypedStack p mode root f.parentSort rest) :
      TypedStack p mode root f.portSort (f :: rest)

theorem TypedStack.read {p mode root sort k} (typed : TypedStack p mode root sort k) :
    readStack p mode root sort (stackWire root k) = .ok k := by
  induction typed with
  | halt => rw [stackWire,readStack.eq_def]; simp [pure,Except.pure]
  | push frame _ ih => exact frame.read root ih

theorem sortAt_read {p : EvaluationLocalWords.Program} {sort : String} {t : Pattern}
    (typed : Object (signature p.presentation) sort t) : sortAt p t = .ok sort := by
  cases typed with
  | app decl children =>
    simp [sortAt,decl,ConstructorEquality.objectAt,(ConstructorEquality.objectsAt_iff ..).mpr children,pure,Except.pure]

theorem readState_eval {p : EvaluationLocalWords.Program} {mode root sort : String} {t : Pattern} {k : List Saved}
    (typed : Object (signature p.presentation) sort t) (stack : TypedStack p mode root sort k) :
    readState p mode root ((State.eval sort t k).wire root) = .ok (.eval sort t k) := by
  simp [State.wire,readState,sortAt_read typed,stack.read,bind,Except.bind,pure,Except.pure]

/-- The source phase of a root attempt determines its remaining word.
Neither it nor the current sort is supplied by an extra wire field. -/
inductive TypedState (p : EvaluationLocalWords.Program) (mode root : String) : State → Prop where
  | eval {sort t k} (obj : Object (signature p.presentation) sort t)
      (stack : TypedStack p mode root sort k) : TypedState p mode root (.eval sort t k)
  | reduce {sort head xs k} (plan : Plan p mode head) (obj : Object (signature p.presentation) sort (.apply head xs))
      (stack : TypedStack p mode root sort k) : TypedState p mode root (.reduce sort (.apply head xs) plan.ending k)
  | ret {sort t k} (obj : Object (signature p.presentation) sort t)
      (stack : TypedStack p mode root sort k) : TypedState p mode root (.ret sort t k)
  | done_ {v} (obj : Object (signature p.presentation) root v) : TypedState p mode root (.done_ v)

theorem TypedState.read {p mode root state} (typed : TypedState p mode root state) :
    readState p mode root (state.wire root) = .ok state := by
  cases typed with
  | eval obj stack => exact readState_eval obj stack
  | ret obj stack =>
    simp [State.wire,readState,sortAt_read obj,stack.read,SourceInventory.ret_ne_eval,
      bind,Except.bind,pure,Except.pure]
  | reduce plan obj stack =>
    simp [State.wire,readState,sortAt_read obj,stack.read,reduce_ne_eval,reduce_ne_ret,plan.read,
      bind,Except.bind,pure,Except.pure]
  | done_ obj =>
    simp [State.wire,value,readState,sortAt_read obj,bind,Except.bind,pure,Except.pure]

theorem TypedState.wire_injective {p mode root s t} (a : TypedState p mode root s) (b : TypedState p mode root t)
    (same : s.wire root = t.wire root) : s = t :=
  Except.ok.inj (a.read.symm.trans (same ▸ b.read))

/-- Qualification of constructor words uses the authored catalogue and
field declarations alone. The presentation may also have binding
constructors. This qualification demands base operands at visited ports. -/
def LocalVisits (p : EvaluationLocalWords.Program) (mode : String) : Prop :=
  (p.catalogue.lookup mode).isSome = true ∧ ∀ g ∈ p.presentation.terms,
    ∃ plan : Plan p mode g.label, ∀ field ∈ plan.visits, Nonempty (Port p g.label field)

def checkVisits (p : EvaluationLocalWords.Program) (mode : String) : Bool :=
  (p.catalogue.lookup mode).isSome && p.presentation.terms.all fun g =>
    (readPlan p mode g.label).toOption.any fun plan =>
      plan.visits.all (fun field => (readPort p g.label field).isOk)

theorem checkVisits_iff {p : EvaluationLocalWords.Program} {mode : String} : checkVisits p mode = true ↔ LocalVisits p mode := by
  simp only [checkVisits,LocalVisits,Bool.and_eq_true,List.all_eq_true]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro g
  apply forall_congr'
  intro _
  constructor
  · intro ok
    cases plan : readPlan p mode g.label with
    | error _ => simp [plan,Except.toOption] at ok
    | ok word =>
      refine ⟨word,fun field member => ?_⟩
      have read : (readPort p g.label field).isOk = true := by
        have : ∀ f ∈ word.visits, (readPort p g.label f).isOk = true := by
          simpa [plan,Except.toOption] using ok
        exact this field member
      cases port : readPort p g.label field with
      | error _ => rw [port] at read; cases read
      | ok found => exact ⟨found⟩
  · rintro ⟨plan,ports⟩
    simp only [plan.read,Except.toOption,Option.any_some,List.all_eq_true]
    intro field member
    obtain ⟨port⟩ := ports field member
    rw [port.read]
    rfl

theorem LocalVisits.plan {p : EvaluationLocalWords.Program} {mode sort head xs} (admitted : LocalVisits p mode)
    (typed : Object (signature p.presentation) sort (.apply head xs)) : Nonempty (Plan p mode head) := by
  cases typed with
  | app decl _ =>
    obtain ⟨g,member,rfl,_,_⟩ := signature_decl decl
    obtain ⟨plan,_⟩ := admitted.2 g member
    exact ⟨plan⟩

private theorem get_operand {sig fields xs} (typed : Objects sig fields xs)
    {i : Nat} {s : String} (slot : fields[i]? = some s) :
    ∃ t, xs[i]? = some t ∧ Object sig s t := by
  induction i generalizing fields xs with
  | zero =>
    cases typed with
    | nil => cases slot
    | cons h _ => exact ⟨_,rfl,Option.some.inj slot ▸ h⟩
  | succ i ih =>
    cases typed with
    | nil => cases slot
    | cons _ rest => exact ih rest slot

/-- Every visit to a sorted constructor exposes a sorted child and a frame
of the same source declaration. This holds for whatever stack will receive
the frame and for every occurrence of a repeated visit. -/
theorem LocalVisits.operand {p : EvaluationLocalWords.Program} {mode sort head xs} (admitted : LocalVisits p mode)
    (typed : Object (signature p.presentation) sort (.apply head xs))
    (plan : Plan p mode head) {i field} (visit : plan.visits[i]? = some field) :
    ∃ (port : Port p head field) (child : Pattern), xs[port.index.val]? = some child ∧
      Object (signature p.presentation) port.sort child ∧ Saved.Typed p mode
        ⟨head,i,port.sort,sort,xs.take port.index.val,xs.drop (port.index.val+1),plan.suffix (i+1)⟩ := by
  cases typed with
  | app decl args =>
    obtain ⟨g,member,rfl,rfl,_⟩ := signature_decl decl
    obtain ⟨word,covered⟩ := admitted.2 g member
    have same : word = plan := Except.ok.inj (word.read.symm.trans plan.read)
    subst word
    obtain ⟨port⟩ := covered field (List.mem_iff_getElem?.mpr ⟨i,visit⟩)
    obtain ⟨child,exact_,sort⟩ := get_operand args (port_in_signature member port decl).1
    have inRange := (List.getElem?_eq_some_iff.mp exact_).1
    have before : (xs.take port.index.val).length = port.index.val := by simp [Nat.min_eq_left inRange.le]
    have split : xs = xs.take port.index.val ++ child :: xs.drop (port.index.val+1) := by
      have tail := List.drop_eq_getElem?_toList_append (l := xs) (i := port.index.val)
      rw [exact_] at tail
      calc
        xs = xs.take port.index.val ++ xs.drop port.index.val := (List.take_append_drop ..).symm
        _ = xs.take port.index.val ++ child :: xs.drop (port.index.val+1) := by rw [tail]; rfl
    refine ⟨port,child,exact_,sort,.suspend member plan visit port (child := child) before ?_⟩
    have whole := Object.app decl args
    rwa [split] at whole

end Mettapedia.GSLT.Compilation.ClosedPremises.Reference.Frames

end
