module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationPrimitives

/-! # Incrementally certified issuance of all ten HOL rules

The two composite rules expose their actual intermediate graph values. Each
growth segment is checked once from the previous summary frontier. Proofs of
full cold agreement, name provenance and prior-row retention are erased.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation
open HOLNativeTermGraph HOLNativeInference
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight

def result (action : Option α) : Option {x // action = some x} :=
  match action with
  | none => none
  | some x => some ⟨x,rfl⟩

structure Issued (c : Cache g) (grants : Array Id) (op : Primitive) (ps : List Parts) where
  graph : Graph
  parts : Parts
  cache : Cache graph
  native : fireWith graphBinding grants g op ps = some (graph,parts)
  evolution : Interns g graph
  stages : ∀ h, Stage g op ps h → ∃ sums, checkTerms h = some sums ∧ Extends h graph

/-- An external interpretation of the resulting type keys restricts to all
earlier stage graphs through their actual retained rows. -/
theorem Issued.stagesFor {g : Graph} {c : Cache g} (i : Issued c grants op ps) (w : Symbols) (world : DecodesTypes w i.graph)
    (ops : Function.Injective w.operator) (constants : Function.Injective w.constant) :
    CheckedStages w g op ps i.graph := by
  have input := world.earlier i.evolution.grows
  have dataOK := checkTerms_spec c.checked
  exact ⟨fun h actual => by
    obtain ⟨v,good,e⟩ := i.stages h actual
    exact ⟨v,good,world.earlier e⟩,
    world,ops,constants,c.names _ _ (input.model.injective_on_rows dataOK.1 dataOK.2.1 ops),c.earlier⟩

def issueSimple (c : Cache g) (grants : Array Id) (op : Primitive) (ps : List Parts)
    (single : Simple op) : Option (Issued c grants op ps) := do
  let ⟨(h,p),made⟩ ← result (fireWith graphBinding grants g op ps)
  have wrote := simpleGrowth single made
  let cached ← c.extend h wrote
  return ⟨h,p,cached,made,wrote,fun v reach => by
    have eq := simpleStage single reach; subst v; exact ⟨c.rows,c.checked,wrote.grows⟩⟩

def issueComb (c : Cache g) (grants : Array Id) (p q : Parts) :
    Option (Issued c grants .mkComb [p,q]) := do
  let ⟨(f,f'),fn⟩ ← result (destEq? g p.conclusion)
  let ⟨(x,x'),arg⟩ ← result (destEq? g q.conclusion)
  let ⟨(g1,u),l⟩ ← result (mkApp g f x)
  let ⟨(g2,v),r⟩ ← result (mkApp g1 f' x')
  have apps := (intern_mkApp l).trans (intern_mkApp r)
  let mid ← c.extend g2 apps
  let ⟨(out,root),equal⟩ ← result (mkEq g2 u v)
  have last := intern_mkEq equal
  let final ← mid.extend out last
  return ⟨out,binaryParts p q root,final,by simp [fireWith,fn,arg,l,r,equal],apps.trans last,by
    intro h reach
    cases reach with
    | start => exact ⟨c.rows,c.checked,(apps.trans last).grows⟩
    | applications fn' arg' l' r' =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (fn.symm.trans fn'))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (arg.symm.trans arg'))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (l.symm.trans l'))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (r.symm.trans r'))
      exact ⟨mid.rows,mid.checked,last.grows⟩⟩

def issueAbs (c : Cache g) (grants : Array Id) (n : Name) (ty : Id) (p : Parts) :
    Option (Issued c grants (.abs n ty) [p]) := do
  let ⟨_,fresh⟩ ← result (guard (!p.hypotheses.any (fun h => (occurrences g n ty)[h]?.getD true)) : Option Unit)
  have freshB := SummaryChecker.guard_true fresh
  let ⟨(l,r),eq⟩ ← result (destEq? g p.conclusion)
  let ⟨(g1,u),left⟩ ← result (HOLNativeTermGraph.abstract g n ty l)
  have first := intern_abstract left
  let cl ← c.extend g1 first
  let ⟨(g2,v),right⟩ ← result (HOLNativeTermGraph.abstract g1 n ty r)
  have second := intern_abstract right
  let cr ← cl.extend g2 second
  let ⟨(out,root),equal⟩ ← result (mkEq g2 u v)
  have last := intern_mkEq equal
  let final ← cr.extend out last
  return ⟨out,⟨p.hypotheses,root,p.grants⟩,final,by
    simp [fireWith,graphBinding,guard,freshB,eq,left,right,equal],(first.trans second).trans last,by
    intro h reach
    cases reach with
    | start => exact ⟨c.rows,c.checked,((first.trans second).trans last).grows⟩
    | abstractLeft eq' left' =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans eq'))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans left'))
      exact ⟨cl.rows,cl.checked,(second.trans last).grows⟩
    | abstractions eq' left' right' =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (eq.symm.trans eq'))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans left'))
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (right.symm.trans right'))
      exact ⟨cr.rows,cr.checked,last.grows⟩⟩

def issue (c : Cache g) (grants : Array Id) (op : Primitive) (ps : List Parts) :
    Option (Issued c grants op ps) :=
  match op with
  | .mkComb => match ps with | [p,q] => issueComb c grants p q | _ => none
  | .abs n t => match ps with | [p] => issueAbs c grants n t p | _ => none
  | .refl _ | .assume _ | .axiom _ | .trans | .eqMp | .deductAntisym | .inst _ | .instType _ | .beta _ =>
    issueSimple c grants _ ps (by trivial)

structure Built (c : Cache g) where
  graph : Graph
  id : Id
  cache : Cache graph
  grows : Extends g graph
  keepsNames : ∀ (i : Id) (row : NamedNode), g.named[i]? = some row → graph.named[i]? = some row

def Cache.buildType (c : Cache g) (k : TyKey) : Option (Built c) := do
  let ⟨(h,i),built⟩ ← result (mkType g k)
  have wrote := intern_mkType built
  return ⟨h,i,← c.extend h wrote,wrote.grows,fun _ _ read => wrote.names ▸ read⟩

theorem namedGrowth (ok : compileNamed g k = some (h,i)) : Interns g h := by
  cases k with
  | var => exact intern_mkFree ok
  | const => exact intern_mkConst ok
  | app =>
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp tail
    exact intern_mkApp built
  | abs =>
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp ok
    exact intern_abstract built

def Cache.buildNamed (c : Cache g) (k : NamedKey) : Option (Built c) := do
  let ⟨(next,nodeId),compiled⟩ ← result (compileNamed g k)
  have wrote := namedGrowth compiled
  let mid ← c.extend next wrote
  let fin := putNamed {next with named := g.named} k nodeId
  have native : pushNamed g k = some fin := by simp [pushNamed,compiled,fin]
  have e : Extends next fin.1 := ⟨rfl,id,id⟩
  have grown := wrote.grows.trans e
  let checked := mid.reframe fin.1 rfl rfl rfl (fun τ κ faithful =>
    let earlier : FaithfulTypes g τ := fun a b ha hb => faithful a b
      (lt_of_lt_of_le ha grown.types_size_le) (lt_of_lt_of_le hb grown.types_size_le)
    pushNamed_sound native (c.names _ _ earlier) earlier)
  return ⟨fin.1,fin.2,checked,grown,fun _ _ read => internBy_retains NamedNode.key g.named ⟨k,nodeId⟩ read⟩

/-- Semantic names for the finite type table, computed in proofs. A future
extension may decode new type addresses without changing an old type. -/
def Cache.symbols (c : Cache g) (ops : Id → TypeOp) (constants : Id → Const) : Symbols :=
  ⟨ops,constants,interpretType g (checkTerms_spec c.checked).2.1 ops⟩

theorem Cache.decodes (c : Cache g) (ops : Id → TypeOp) (constants : Id → Const)
    (operatorIds : Function.Injective ops) (boolean : ops g.ops.boolOp = TypeOp.bool)
    (function : ops g.ops.fnOp = TypeOp.function) (equality : constants g.ops.eqConst = Const.equality) :
    DecodesTypes (c.symbols ops constants) g := by
  have model := interpretType_model g (checkTerms_spec c.checked).2.1 ops
  exact ⟨boolean,fun i same => operatorIds (same.trans boolean.symm),function,equality,
    fun i n read => model i _ read,fun i k args read => model i _ read⟩

/-- Physical type addresses retain their exact tree meaning across a graph
extension, even if the two histories are interpreted independently. -/
theorem type_agreement (e : Extends g h) (older : TypeOrder g)
    (initial : TypeModel g ops τ) (final : TypeModel h ops σ) (i : Id) (live : i < g.types.size) :
    τ i = σ i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have read := Array.getElem?_eq_getElem (xs := g.types) live
    have left := initial _ _ read
    have right := final _ _ (e.types read)
    cases row : g.types[i] with
    | var n => exact (by simpa [row] using left : τ i = .var n).trans (by simpa [row] using right.symm)
    | op sym args =>
      have here : g.types[i]? = some (.op sym args) := by simpa [row] using read
      rw [initial _ _ here,final _ _ (e.types here)]
      apply congrArg (Ty.op (ops sym))
      apply List.map_congr_left
      intro id member
      have prior := older i sym args here id member
      exact ih id prior (lt_trans prior live)

/-- A proof occurrence and its retained metadata share the exact same state. -/
structure Resident where
  store : State
  cache : Cache store.graph

def Resident.start (g : Graph) : Option Resident := do
  let c ← HOLNativePreservation.start g
  return ⟨⟨g,#[],#[]⟩,c⟩

structure Transition (s : Resident) (grants : Array Id) (code : Instruction) where
  parents : List Parts
  found : code.parents.mapM (view s.store) = some parents
  issued : Issued s.cache grants code.rule parents

def prepare (s : Resident) (grants : Array Id) (code : Instruction) : Option (Transition s grants code) := do
  let ⟨parents,read⟩ ← result (code.parents.mapM (view s.store))
  return ⟨parents,read,← issue s.cache grants code.rule parents⟩

def Transition.next {code : Instruction} (t : Transition s grants code) : Resident :=
  ⟨publish s.store t.issued.graph t.issued.parts code,t.issued.cache⟩

theorem Transition.native {code : Instruction} (t : Transition s grants code) :
    HOLNativeInference.step grants s.store code = some t.next.store := by
  simp [HOLNativeInference.step,stepWith,t.found,t.issued.native,Transition.next]

def Resident.run (grants : Array Id) (s : Resident) : List Instruction → Option Resident
  | [] => some s
  | code::rest => do (← prepare s grants code).next.run grants rest

theorem run_projects {grants : Array Id} {s out : Resident} (code : List Instruction)
    (ok : s.run grants code = some out) :
    runDAG grants s.store code = some out.store := by
  induction code generalizing s with
  | nil => cases ok; rfl
  | cons i rest ih =>
    change (prepare s grants i).bind (fun t => t.next.run grants rest) = some out at ok
    obtain ⟨t,_,more⟩ := Option.bind_eq_some_iff.mp ok
    change (stepWith graphBinding grants s.store i).bind (fun n => runDAGWith graphBinding grants n rest) = _
    exact Option.bind_eq_some_iff.mpr ⟨t.next.store,t.native,ih more⟩

theorem Cache.buildType_native {c : Cache g} {b : Built c} (ok : c.buildType k = some b) :
    mkType g k = some (b.graph,b.id) := by
  obtain ⟨⟨⟨h,i⟩,built⟩,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj done; exact built

theorem Cache.buildNamed_native {c : Cache g} {b : Built c} (ok : c.buildNamed k = some b) :
    pushNamed g k = some (b.graph,b.id) := by
  obtain ⟨⟨⟨h,i⟩,compiled⟩,_,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj done
  simp [pushNamed,compiled]

theorem run_three {grants : Array Id} {keys : Array Primitive} {fs : List FlatOp} {ds : List Instruction}
    {s out : Resident} (link : Linked keys fs ds) (ok : s.run grants ds = some out) :
    runDAG grants s.store ds = some out.store ∧ runFlat grants keys s.store fs = some out.store ∧
      runFrames grants s.store (ds.flatMap frameBlock) = some out.store := by
  obtain ⟨flat,frames⟩ := concrete_triangle grants link s.store
  have reached := run_projects ds ok
  exact ⟨reached,flat.trans reached,frames.symm.trans reached⟩


protected theorem result_on {value : α} {action : Option α} (ok : action = some value) :
    result action = some ⟨value,ok⟩ := by cases ok; rfl
open Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation (result_on)

private theorem resumes {c : Cache g} {h : Graph} (growth : Interns g h)
    (cold : (checkTerms h).isSome = true) : ∃ next, c.extend h growth = some next := by
  obtain ⟨rows,seen⟩ := Option.isSome_iff_exists.mp cold
  obtain ⟨v,read,_⟩ := Option.map_eq_some_iff.mp ((c.extend_exact h growth).trans seen)
  exact ⟨v,read⟩

private theorem simple_complete (c : Cache g) (single : Simple op)
    (accepted : fireWith graphBinding grants g op ps = some (h,p)) (cold : (checkTerms h).isSome = true) :
    (issueSimple c grants op ps single).isSome = true := by
  obtain ⟨next,ok⟩ := resumes (c := c) (simpleGrowth single accepted) cold
  simp [issueSimple,result_on accepted,ok]

private theorem continues {m : Option α} {f : α → Option β} (got : m = some x) (more : (f x).isSome = true) :
    (m.bind f).isSome = true := by rw [got]; exact more

private theorem comb_complete (c : Cache g) (accepted : fireWith graphBinding grants g .mkComb [l,r] = some (h,p))
    (cold : (checkTerms h).isSome = true) (staged : ∀ s, Stage g .mkComb [l,r] s → (checkTerms s).isSome = true) :
    (issueComb c grants l r).isSome = true := by
  obtain ⟨⟨f,f'⟩,fn,pa⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨x,x'⟩,arg,pl⟩ := Option.bind_eq_some_iff.mp pa
  obtain ⟨⟨g1,u⟩,left,pr⟩ := Option.bind_eq_some_iff.mp pl
  obtain ⟨⟨g2,v⟩,right,pe⟩ := Option.bind_eq_some_iff.mp pr
  obtain ⟨⟨out,id⟩,eq,done⟩ := Option.bind_eq_some_iff.mp pe
  cases Option.some.inj done
  obtain ⟨cm,mid⟩ := resumes (c := c) ((intern_mkApp left).trans (intern_mkApp right))
    (staged g2 (.applications fn arg left right))
  obtain ⟨_,final⟩ := resumes (c := cm) (intern_mkEq eq) cold
  unfold issueComb
  apply continues (result_on fn)
  apply continues (result_on arg)
  apply continues (result_on left)
  apply continues (result_on right)
  apply continues mid
  apply continues (result_on eq)
  exact continues final rfl

private theorem abs_complete (c : Cache g) (accepted : fireWith graphBinding grants g (.abs n ty) [input] = some (h,p))
    (cold : (checkTerms h).isSome = true) (staged : ∀ s, Stage g (.abs n ty) [input] s → (checkTerms s).isSome = true) :
    (issueAbs c grants n ty input).isSome = true := by
  obtain ⟨freshResult,fresh,pre⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨l,r⟩,eq,pl⟩ := Option.bind_eq_some_iff.mp pre
  obtain ⟨⟨g1,u⟩,left,pr⟩ := Option.bind_eq_some_iff.mp pl
  obtain ⟨⟨g2,v⟩,right,pe⟩ := Option.bind_eq_some_iff.mp pr
  obtain ⟨⟨out,id⟩,equal,done⟩ := Option.bind_eq_some_iff.mp pe
  cases Option.some.inj done
  obtain ⟨cl,clOK⟩ := resumes (c := c) (intern_abstract left) (staged g1 (.abstractLeft eq left))
  obtain ⟨cr,crOK⟩ := resumes (c := cl) (intern_abstract right) (staged g2 (.abstractions eq left right))
  obtain ⟨_,fin⟩ := resumes (c := cr) (intern_mkEq equal) cold
  change HOLNativeTermGraph.abstract g n ty l = some (g1,u) at left
  change HOLNativeTermGraph.abstract g1 n ty r = some (g2,v) at right
  unfold issueAbs
  apply continues (result_on fresh)
  apply continues (result_on eq)
  apply continues (result_on left)
  apply continues clOK
  apply continues (result_on right)
  apply continues crOK
  apply continues (result_on equal)
  exact continues fin rfl

/-- On a successful native instruction the warm issuer has exactly the same
acceptance domain as checking its reached stages and final graph from cold. -/
theorem issue_accepts_iff (c : Cache g) (accepted : fireWith graphBinding grants g op ps = some (h,p)) :
    (issue c grants op ps).isSome = true ↔ (checkTerms h).isSome = true ∧
      ∀ graph, Stage g op ps graph → (checkTerms graph).isSome = true := by
  constructor
  · intro yes
    obtain ⟨issued,_⟩ := Option.isSome_iff_exists.mp yes
    have eq := (Prod.mk.inj (Option.some.inj (issued.native.symm.trans accepted))).1
    refine ⟨by rw [←eq,issued.cache.checked]; rfl,?_⟩
    intro graph stage
    obtain ⟨_,checked,_⟩ := issued.stages graph stage
    rw [checked]; rfl
  · rintro ⟨last,staged⟩
    cases op with
    | mkComb =>
      cases ps <;> try contradiction
      rename_i a t; cases t <;> try contradiction
      rename_i b t; cases t <;> try contradiction
      exact comb_complete c accepted last staged
    | abs n ty =>
      cases ps <;> try contradiction
      rename_i a t; cases t <;> try contradiction
      exact abs_complete c accepted last staged
    | _ => exact simple_complete c (by trivial) accepted last

theorem run_growth {s out : Resident} (ds : List Instruction) (ok : s.run grants ds = some out) :
    Interns s.store.graph out.store.graph := by
  induction ds generalizing s with
  | nil => cases ok; exact .refl
  | cons i rest ih =>
    change (prepare s grants i).bind (fun t => t.next.run grants rest) = some out at ok
    obtain ⟨t,_,more⟩ := Option.bind_eq_some_iff.mp ok
    exact t.issued.evolution.trans (ih more)

/-- Evidence for the independent native machine, including the premises of
its all-rule source correspondence at each actual instruction. -/
inductive CheckedHistory (w : Symbols) (grants : Array Id) : State → List Instruction → State → Prop where
  | nil (s) : CheckedHistory w grants s [] s
  | cons {s next out : State} {i : Instruction} {rest : List Instruction} {ps : List Parts}
      (selected : i.parents.mapM (view s) = some ps)
      (stages : CheckedStages w s.graph i.rule ps next.graph)
      (issued : HOLNativeInference.step grants s i = some next)
      (continues : CheckedHistory w grants next rest out) :
      CheckedHistory w grants s (i::rest) out

/-- A single interpretation of the final type table works throughout the
history. All validation and intermediate-stage evidence comes from execution. -/
theorem run_checked_history {s out : Resident} (ds : List Instruction) (ok : s.run grants ds = some out)
    (w : Symbols) (model : DecodesTypes w out.store.graph)
    (ops : Function.Injective w.operator) (constants : Function.Injective w.constant) :
    CheckedHistory w grants s.store ds out.store := by
  induction ds generalizing s with
  | nil => cases ok; exact .nil _
  | cons i rs ih =>
    change (prepare s grants i).bind (fun t => t.next.run grants rs) = some out at ok
    obtain ⟨t,_,more⟩ := Option.bind_eq_some_iff.mp ok
    have through := (run_growth rs more).grows
    exact .cons t.found (t.issued.stagesFor w (model.earlier through) ops constants) t.native (ih more)

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservation
