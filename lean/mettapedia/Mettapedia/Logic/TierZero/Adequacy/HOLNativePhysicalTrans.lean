import Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysical

/-! Ordinary Transform publication for TRANS over a resident result, and
ASSUME. The TRANS request carries a candidate result address. Every equality
spine is inspected as term and type rows, including the candidate. A lookup
in either interning table must give the same physical address for an equal
key. The clauses record the instruction and its ordered parent occurrences. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalTrans

open HOLNativeTermGraph
open HOLNativeInference (Parts Origin Primitive)
open HOLNativePhysical (EqualityMatch ports present ports_sound ports_complete)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Scoped.Physical (Store bag)
open IndexedOccurrences (label)

inductive Command where
  | trans (first second candidate : Id) (origin : Origin)
  | assume (term : Id) (origin : Origin)
  | issued (pc : Id) (rule : Primitive) (parents : List Id) (origin : Origin)
  deriving DecidableEq

abbrev Data := HOLNativePhysical.Fact
abbrev Fact := Sum Data Command

def inputs (cmd : Command) (pc : Id) : List Fact := [.inr cmd,.inl (.cursor pc)]

def clause (cmd : Command) (pc : Id) (reads : List Data) (issued : Parts)
    (rule : Primitive) (parents : List Id) (origin : Origin) : RuleInstance Fact :=
  ⟨inputs cmd pc, reads.map Sum.inl, [], [],
    [.inl (.cursor (pc+1)), .inl (.theoremRow pc issued), .inr (.issued pc rule parents origin)]⟩

abbrev Fires (s : Store Fact) (r : RuleInstance Fact) :=
  ∃ after : Store Fact, Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action Fact) label r s after

structure Snapshot (g : Graph) (issued : Id → Option Parts) (s : Store Fact) (cmd : Command) (pc : Nat) : Prop where
  consistent : (GroundAtomEffects.action Fact).Consistent s.equations
  ready : (↑(inputs cmd pc) : Multiset Fact) ≤ bag s
  inventory : ∀ f, HOLNativePhysical.isData f →
    (Sum.inl f ∈ bag s - ↑(inputs cmd pc) ↔ present g issued f)

theorem fires_iff {g issued s cmd pc} (state : Snapshot g issued s cmd pc)
    (reads : List Data) (out op ps origin) (data : ∀ f ∈ reads, HOLNativePhysical.isData f) :
    Fires s (clause cmd pc reads out op ps origin) ↔ ∀ f ∈ reads, present g issued f := by
  let rule := clause cmd pc reads out op ps origin
  constructor
  · rintro ⟨after,pick,valid,rfl⟩ f m
    have haveReads := (GroundAtomEffects.admits_of_valid valid).reads
    exact (state.inventory f (data f m)).mp (haveReads (.inl f) (by simpa [clause] using m))
  · intro seen
    have admits : GroundAtomEffects.Admits rule (bag s) := by
      refine ⟨state.ready,?_,by simp [rule,clause,SubstitutionAction.Models],by simp [rule,clause]⟩
      intro f m
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp m
      exact (state.inventory k (data k hk)).mpr (seen k hk)
    obtain ⟨after,step,_⟩ := (GroundAtomEffects.step_exists_iff label s rule state.consistent
      IndexedOccurrences.supply (GroundAtomEffects.output rule (bag s))).mpr ⟨admits,rfl⟩
    exact ⟨after,step⟩

theorem effect {s after : Store Fact} {cmd pc reads out op ps origin}
    (fired : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action Fact) label (clause cmd pc reads out op ps origin) s after) :
    bag after = bag s - ↑(inputs cmd pc) +
      ↑([Sum.inl (.cursor (pc+1)), .inl (.theoremRow pc out), .inr (.issued pc op ps origin)] : List Fact) := by
  obtain ⟨_,valid,rfl⟩ := fired
  exact GroundAtomEffects.output_of_valid valid

/-- Distinct occupied addresses have distinct keys. This is a property of the
actual arrays, independent of the requested operation. -/
def UniqueKeys (keys : α → β) (rows : Array α) : Prop :=
  ∀ (i j : Nat) (x y : α), rows[i]? = some x → rows[j]? = some y → keys x = keys y → i = j

structure Canonical (g : Graph) : Prop where
  types : UniqueKeys id g.types
  terms : UniqueKeys TermNode.key g.terms
  builtinTypes : g.ops.fnOp ≠ g.ops.boolOp

private theorem resident {α β} [DecidableEq β] {key : α → β} {rows : Array α}
    (unique : UniqueKeys key rows) {i : Nat} {row : α} (atId : rows[i]? = some row)
    (new : α) (same : key row = key new) : internBy key rows new = (rows,i) := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp atId
  have found : rows.findIdx? (fun y => decide (key y = key new)) = some i := by
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨lt,by simp [eq,same],?_⟩
    intro j h positive
    have jl : j < rows.size := Nat.lt_trans h lt
    have atJ : rows[j]? = some rows[j] := Array.getElem?_eq_getElem jl
    exact (Nat.ne_of_lt h) (unique j i _ _ atJ atId ((of_decide_eq_true positive).trans same.symm))
  simp [internBy,found]

private theorem storedType {g : Graph} (canon : Canonical g) {i k} (atId : g.types[i]? = some k) :
    putType g k = (g,i) := by
  simp [putType,intern,resident canon.types atId k rfl]

private theorem storedTerm {g : Graph} (canon : Canonical g) {i row} (atId : g.terms[i]? = some row)
    (new : TermNode) (same : row.key = new.key) : putNode g new = (g,i) := by
  simp [putNode,resident canon.terms atId new same]

/-- Result staging also reads the actual operand-domain row. Its resident
constant and partial application are closed, as required by mkApp; the
freshness of an allocation is not presumed from an equality-shaped term. -/
def stagePorts (ops : Builtins) (root left right : Id) (domainKey : TyKey) (w : EqualityMatch) : List Data :=
  .typeRow w.domain domainKey :: ports ops root left right {w with rootNeed := 0, constNeed := 0, fnNeed := 0}

def Staged (g : Graph) (root left right : Id) : Prop :=
  ∃ domainKey w, ∀ f ∈ stagePorts g.ops root left right domainKey w, present g (fun _ => none) f

theorem staged_dest {g root left right} (ok : Staged g root left right) :
    destEq? g root = some (left,right) := by
  obtain ⟨d,w,rows⟩ := ok
  exact ports_sound g _ {w with rootNeed := 0,constNeed := 0,fnNeed := 0} (fun f m => rows f (List.mem_cons_of_mem _ m))

theorem staged_closed {g root left right} (ok : Staged g root left right) : closedB g root = true := by
  obtain ⟨domain,w,rows⟩ := ok
  have observed := rows (.term root ⟨.app w.leftFn right,w.boolType,0⟩) (by simp [stagePorts,ports])
  simp [closedB,show g.terms[root]? = some ⟨.app w.leftFn right,w.boolType,0⟩ from observed]

theorem staged_mkEq {g root left right} (canon : Canonical g) (stage : Staged g root left right) :
    mkEq g left right = some (g,root) := by
  obtain ⟨dom,w,rows⟩ := stage
  simp [stagePorts,ports,present] at rows
  obtain ⟨domainAt,rootAt,fnAt,conAt,annAt,partAt,boolAt,leftAt,rightAt⟩ := rows
  have inType {i : Nat} {k} (h : g.types[i]? = some k) : i < g.types.size :=
    (Array.getElem?_eq_some_iff.mp h).1
  have boolean : boolTy g = (g,w.boolType) := storedType canon boolAt
  have arrow {a b k : Id} {ak bk : TyKey} (ha : g.types[a]? = some ak) (hb : g.types[b]? = some bk)
      (hk : g.types[k]? = some (.op g.ops.fnOp [a,b])) : mkArrow g a b = some (g,k) := by
    simp [mkArrow,mkType,typeKeyOK,inType ha,inType hb,canon.builtinTypes,storedType canon hk]
  have constant : mkConst g g.ops.eqConst w.annotation = some (g,w.constant) := by
    simp [mkConst,inType annAt,storedTerm canon conAt ⟨.const g.ops.eqConst w.annotation,w.annotation,0⟩ rfl]
  have partialApp : mkApp g w.constant left = some (g,w.leftFn) := by
    simp [mkApp,closedB,appCode,conAt,leftAt,annAt,
      storedTerm canon fnAt ⟨.app w.constant left,w.partialType,0⟩ rfl]
  have finalApp : mkApp g w.leftFn right = some (g,root) := by
    simp [mkApp,closedB,appCode,fnAt,rightAt,partAt,
      storedTerm canon rootAt ⟨.app w.leftFn right,w.boolType,0⟩ rfl]
  simp [mkEq,typeOf?,leftAt,rightAt,boolean,arrow domainAt boolAt partAt,
    arrow domainAt partAt annAt,constant,partialApp,finalApp]

structure Match where
  left : Id
  middle : Id
  right : Id
  leftSpine : EqualityMatch
  rightSpine : EqualityMatch
  resultSpine : EqualityMatch
  domainKey : TyKey

def transReads (ops : Builtins) (i j : Id) (p q : Parts) (c : Id) (w : Match) : List Data :=
  [.theoremRow i p,.theoremRow j q] ++
    (ports ops p.conclusion w.left w.middle w.leftSpine ++
    (ports ops q.conclusion w.middle w.right w.rightSpine ++
     stagePorts ops c w.left w.right w.domainKey w.resultSpine))

def transRule (ops : Builtins) (pc first second : Id) (origin : Origin) (p q : Parts) (c : Id) (w : Match) :=
  clause (.trans first second c origin) pc (transReads ops first second p q c w)
    (HOLNativePhysical.conclusion p q c) .trans [first,second] origin

def Allowed (g : Graph) (pc first second : Id) (origin : Origin) (p q : Parts) (c : Id) (s : Store Fact) :=
  ∃ w, Fires s (transRule g.ops pc first second origin p q c w)

private theorem data_reads (ops : Builtins) (i j : Id) (p q : Parts) (c : Id) (w : Match) :
    ∀ f ∈ transReads ops i j p q c w, HOLNativePhysical.isData f := by
  simp [transReads,stagePorts,ports,HOLNativePhysical.isData]

/-- Characterization entirely in terms of the two prior theorem addresses
and three equality spines. The same middle address is used in both reads. -/
theorem trans_iff {g issued s pc i j c origin} (snapshot : Snapshot g issued s (.trans i j c origin) pc)
    (p q : Parts) :
    Allowed g pc i j origin p q c s ↔ issued i = some p ∧ issued j = some q ∧
      ∃ l m r, destEq? g p.conclusion = some (l,m) ∧ destEq? g q.conclusion = some (m,r) ∧ Staged g c l r := by
  constructor
  · rintro ⟨w,step⟩
    have read := (fires_iff snapshot _ _ _ _ _ (data_reads g.ops i j p q c w)).mp step
    unfold transReads at read
    simp only [List.forall_mem_append] at read
    refine ⟨read.1 (.theoremRow i p) (by simp), read.1 (.theoremRow j q) (by simp),w.left,w.middle,w.right,
      ports_sound g issued w.leftSpine read.2.1, ports_sound g issued w.rightSpine read.2.2.1,
      w.domainKey,w.resultSpine,?_⟩
    simpa [stagePorts,ports,present] using read.2.2.2
  · rintro ⟨hi,hj,l,m,r,left,right,dk,out,stored⟩
    obtain ⟨a,ha⟩ := ports_complete g issued left
    obtain ⟨b,hb⟩ := ports_complete g issued right
    let w : Match := ⟨l,m,r,a,b,out,dk⟩
    refine ⟨w, (fires_iff snapshot _ _ _ _ _ (data_reads g.ops i j p q c w)).mpr ?_⟩
    simp only [transReads,List.forall_mem_append]
    refine ⟨?_,ha,hb,?_⟩
    · simpa [present] using And.intro hi hj
    · simpa [w,stagePorts,ports,present] using stored

/-- A legal physical commit determines the native result at the reserved
publication slot, with the original parent occurrences and provenance. -/
theorem trans_sound (ops : HOLNativeInference.BindingOps) (grants : Array Id) (n : HOLNativeInference.State)
    (i j c : Id) (origin : Origin) (p q : Parts) (s : Store Fact) (canon : Canonical n.graph)
    (snapshot : Snapshot n.graph (HOLNativeInference.view n) s (.trans i j c origin) n.proofs.size)
    (allowed : Allowed n.graph n.proofs.size i j origin p q c s) :
    HOLNativeInference.stepWith ops grants n ⟨.trans,[i,j],origin⟩ =
      some (HOLNativeInference.publish n n.graph (HOLNativeInference.binaryParts p q c) ⟨.trans,[i,j],origin⟩) := by
  obtain ⟨hi,hj,l,m,r,ha,hb,staged⟩ := (trans_iff snapshot p q).mp allowed
  simp [HOLNativeInference.stepWith,hi,hj,List.mapM_cons,HOLNativeInference.fireWith,ha,hb,staged_mkEq canon staged]

/-- Full agreement, in both directions, for a resident equality connecting
the outside ends of the two independently inspected native source equalities.
The middle IDs can disagree: in that case both receivers refuse. -/
theorem trans_resident_iff (ops : HOLNativeInference.BindingOps) (grants : Array Id) (n : HOLNativeInference.State)
    {i j c origin p q s l m m' r} (canon : Canonical n.graph)
    (snapshot : Snapshot n.graph (HOLNativeInference.view n) s (.trans i j c origin) n.proofs.size)
    (first : HOLNativeInference.view n i = some p) (second : HOLNativeInference.view n j = some q)
    (left : destEq? n.graph p.conclusion = some (l,m)) (right : destEq? n.graph q.conclusion = some (m',r))
    (candidate : Staged n.graph c l r) :
    Allowed n.graph n.proofs.size i j origin p q c s ↔
      HOLNativeInference.stepWith ops grants n ⟨.trans,[i,j],origin⟩ =
        some (HOLNativeInference.publish n n.graph (HOLNativeInference.binaryParts p q c) ⟨.trans,[i,j],origin⟩) := by
  refine ⟨trans_sound ops grants n i j c origin p q s canon snapshot,?_⟩
  intro native
  by_cases same : m = m'
  · subst m'
    exact (trans_iff snapshot p q).mpr ⟨first,second,l,m,r,left,right,candidate⟩
  · simp [HOLNativeInference.stepWith,first,second,List.mapM_cons,HOLNativeInference.fireWith,left,right,same] at native

theorem bad_middle {g issued s pc i j c origin p q l m m' r}
    (snapshot : Snapshot g issued s (.trans i j c origin) pc)
    (left : destEq? g p.conclusion = some (l,m)) (right : destEq? g q.conclusion = some (m',r))
    (wrong : m ≠ m') : ¬ Allowed g pc i j origin p q c s := by
  intro accept
  obtain ⟨_,_,u,v,w,a,b,_⟩ := (trans_iff snapshot p q).mp accept
  have x := Option.some.inj (left.symm.trans a)
  have y := Option.some.inj (b.symm.trans right)
  exact wrong ((congrArg Prod.snd x).trans (congrArg Prod.fst y))

theorem wrong_result {g issued s pc i j c origin p q l m r l' r'}
    (snapshot : Snapshot g issued s (.trans i j c origin) pc)
    (left : destEq? g p.conclusion = some (l,m)) (right : destEq? g q.conclusion = some (m,r))
    (result : destEq? g c = some (l',r')) (wrong : (l,r) ≠ (l',r')) : ¬ Allowed g pc i j origin p q c s := by
  intro accept
  obtain ⟨_,_,u,v,w,a,b,staged⟩ := (trans_iff snapshot p q).mp accept
  cases Option.some.inj (left.symm.trans a)
  cases Option.some.inj (right.symm.trans b)
  exact wrong (Option.some.inj ((staged_dest staged).symm.trans result))

/-- If the two source IDs coincide, both read ports refer to that one prior
occurrence. Publication still records two cites, and consumes neither one. -/
theorem repeated_parent {g issued s pc i c origin p a}
    (snapshot : Snapshot g issued s (.trans i i c origin) pc)
    (source : issued i = some p) (loop : destEq? g p.conclusion = some (a,a)) (result : Staged g c a a) :
    ∃ w after,
      Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step
        (GroundAtomEffects.action Fact) label (transRule g.ops pc i i origin p p c w) s after := by
  obtain ⟨w,after,ok⟩ := (trans_iff snapshot p p).mpr ⟨source,source,a,a,a,loop,loop,result⟩
  exact ⟨w,after,ok⟩

def assumeReads (ops : Builtins) (t ty : Id) (key : TermKey) : List Data :=
  [.term t ⟨key,ty,0⟩,.typeRow ty (.op ops.boolOp [])]

def assumeRule (ops : Builtins) (pc t : Id) (origin : Origin) (ty : Id) (key : TermKey) : RuleInstance Fact :=
  clause (.assume t origin) pc (assumeReads ops t ty key) ⟨[t],t,[]⟩ (.assume t) [] origin

def AssumeAllowed (g : Graph) (pc t : Id) (origin : Origin) (s : Store Fact) :=
  ∃ ty key, Fires s (assumeRule g.ops pc t origin ty key)

theorem assume_iff {g issued s pc t origin} (snapshot : Snapshot g issued s (.assume t origin) pc) :
    AssumeAllowed g pc t origin s ↔ HOLNativeInference.isBoolean g t = true := by
  have data ty key : ∀ f ∈ assumeReads g.ops t ty key, HOLNativePhysical.isData f := by
    simp [assumeReads,HOLNativePhysical.isData]
  constructor
  · rintro ⟨ty,k,step⟩
    obtain ⟨tm, tp⟩ := (by simpa [assumeReads,present] using
      (fires_iff snapshot _ _ _ _ _ (data ty k)).mp step)
    simp [HOLNativeInference.isBoolean,tm,tp]
  · intro yes
    unfold HOLNativeInference.isBoolean at yes
    split at yes <;> try contradiction
    rename_i key ty nodeAt
    split at yes <;> try contradiction
    rename_i sym typeAt
    change (sym == g.ops.boolOp) = true at yes
    have same := beq_iff_eq.mp yes
    subst sym
    refine ⟨ty,key,(fires_iff snapshot _ _ _ _ _ (data ty key)).mpr ?_⟩
    simpa [assumeReads,present] using And.intro nodeAt typeAt

theorem assume_issue (ops : HOLNativeInference.BindingOps) (grants : Array Id) (n : HOLNativeInference.State)
    (t : Id) (origin : Origin) (s : Store Fact)
    (snapshot : Snapshot n.graph (HOLNativeInference.view n) s (.assume t origin) n.proofs.size) :
    AssumeAllowed n.graph n.proofs.size t origin s ↔
      HOLNativeInference.stepWith ops grants n ⟨.assume t,[],origin⟩ =
        some (HOLNativeInference.publish n n.graph ⟨[t],t,[]⟩ ⟨.assume t,[],origin⟩) := by
  rw [assume_iff snapshot]
  cases h : HOLNativeInference.isBoolean n.graph t <;>
    simp [HOLNativeInference.stepWith,HOLNativeInference.fireWith,h]

private theorem intern_read [DecidableEq α] (xs : Array α) (x : α) :
    (intern xs x).1[(intern xs x).2]? = some x := by
  unfold intern internBy
  split
  · rename_i i found
    obtain ⟨bound,same,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    have equality : xs[i] = x := of_decide_eq_true same
    simpa [equality] using (Array.getElem?_eq_getElem bound)
  · simp

theorem published_parts (s : HOLNativeInference.State) (g : Graph) (p : Parts) (code : HOLNativeInference.Instruction) :
    HOLNativeInference.view (HOLNativeInference.publish s g p code) s.proofs.size =
      some ⟨HOLNativeInference.canonicalSet p.hypotheses,p.conclusion,HOLNativeInference.canonicalSet p.grants⟩ := by
  let stmt : HOLNativeInference.SequentNode := ⟨HOLNativeInference.canonicalSet p.hypotheses,p.conclusion⟩
  have found := intern_read s.sequents stmt
  cases h : intern s.sequents stmt with
  | mk ss i =>
    have stored : ss[i]? = some stmt := by simpa [h] using found
    simp [HOLNativeInference.view,HOLNativeInference.publish,← show stmt =
      ⟨HOLNativeInference.canonicalSet p.hypotheses,p.conclusion⟩ from rfl,h,stored,stmt]

theorem trans_published (ops : HOLNativeInference.BindingOps) (grants : Array Id) (n : HOLNativeInference.State)
    {i j c origin p q s} (canon : Canonical n.graph)
    (snapshot : Snapshot n.graph (HOLNativeInference.view n) s (.trans i j c origin) n.proofs.size)
    (allowed : Allowed n.graph n.proofs.size i j origin p q c s) :
    ∃ after, HOLNativeInference.stepWith ops grants n ⟨.trans,[i,j],origin⟩ = some after ∧
      HOLNativeInference.view after n.proofs.size = some (HOLNativePhysical.conclusion p q c) ∧
      ∃ node, after.proofs[n.proofs.size]? = some node ∧
        node.rule = .trans ∧ node.parents = [i,j] ∧ node.origin = origin := by
  have ran := trans_sound ops grants n i j c origin p q s canon snapshot allowed
  exact ⟨_,ran,published_parts ..,(HOLNativeInference.step_publishes ops grants ran).2⟩

/-- A concrete finite inventory can be installed from the two syntax arrays
and any finite cache of previously issued theorem parts. -/
def indexed (a : Array α) (make : Id → α → Data) : List Data :=
  (List.range a.size).filterMap fun i => a[i]?.map (make i)

private theorem indexed_mem (a : Array α) (make : Id → α → Data) (f : Data) :
    f ∈ indexed a make ↔ ∃ i val, a[i]? = some val ∧ make i val = f := by
  simp only [indexed,List.mem_filterMap,List.mem_range,Option.map_eq_some_iff]
  constructor
  · rintro ⟨i,_,x,found,eq⟩
    exact ⟨i,x,found,eq⟩
  · rintro ⟨i,x,found,eq⟩
    exact ⟨i,(Array.getElem?_eq_some_iff.mp found).1,x,found,eq⟩

def dataRows (g : Graph) (theorems : Array Parts) : List Data :=
  indexed g.terms .term ++ indexed g.types .typeRow ++ indexed theorems .theoremRow

theorem dataRows_iff (g : Graph) (theorems : Array Parts) (f : Data) (kind : HOLNativePhysical.isData f) :
    f ∈ dataRows g theorems ↔ present g (fun i => theorems[i]?) f := by
  cases f <;> simp [dataRows,indexed_mem,present,HOLNativePhysical.isData] at *

theorem snapshot_exists (g : Graph) (theorems : Array Parts) (cmd : Command) (pc : Id) :
    ∃ s : Store Fact, Snapshot g (fun i => theorems[i]?) s cmd pc := by
  let data : List Fact := (dataRows g theorems).map Sum.inl
  let reserved : Multiset Fact := ↑(inputs cmd pc)
  obtain ⟨world,labels⟩ := IndexedOccurrences.realize (reserved + (↑data : Multiset Fact))
  let s : Store Fact := ⟨[],world⟩
  have before : bag s = reserved + ↑data := labels
  refine ⟨s,⟨⟨(),by simp [s,SubstitutionAction.Models]⟩,?_,?_⟩⟩
  · rw [before]; exact Multiset.le_add_right _ _
  · intro f kind
    change Sum.inl f ∈ bag s - reserved ↔ _
    rw [before,add_tsub_cancel_left]
    simpa [data] using dataRows_iff g theorems f kind

/-- Finite, executable sufficient test for the uniqueness assumptions. -/
theorem uniqueKeys_of_nodup {a : Array α} {key : α → β} (ok : (a.toList.map key).Nodup) : UniqueKeys key a := by
  intro i j x y hi hj same
  obtain ⟨il,xi⟩ := Array.getElem?_eq_some_iff.mp hi
  obtain ⟨jl,yj⟩ := Array.getElem?_eq_some_iff.mp hj
  let fi : Fin (a.toList.map key).length := ⟨i,by simpa using il⟩
  let fj : Fin (a.toList.map key).length := ⟨j,by simpa using jl⟩
  have eq : (a.toList.map key).get fi = (a.toList.map key).get fj := by simpa [fi,fj,List.get_eq_getElem,xi,yj] using same
  exact congrArg Fin.val (List.nodup_iff_injective_get.mp ok eq)

namespace Controls
open Mettapedia.Languages.OpenTheory (Name)

private def x := TermKey.free (.global "x") 0
private def y := TermKey.free (.global "y") 0
private def z := TermKey.free (.global "z") 0
private def residentGraph : Graph := {
  types := #[.op 1 [],.op 0 [0,0],.op 0 [0,1]]
  terms := #[⟨x,0,0⟩,⟨y,0,0⟩,⟨z,0,0⟩,⟨.const 0 2,2,0⟩,⟨.app 3 0,1,0⟩,
             ⟨.app 4 1,0,0⟩,⟨.app 3 1,1,0⟩,⟨.app 6 2,0,0⟩,⟨.app 4 2,0,0⟩,⟨.app 4 0,0,0⟩] }
private def p : Parts := ⟨[0,1],5,[8,2]⟩
private def q : Parts := ⟨[1,2],7,[2,6]⟩
private def self : Parts := ⟨[0],9,[2]⟩
private def source : Array Parts := #[p,q,self]
private def tag : Origin := ("resident",0)

theorem canonical : Canonical residentGraph :=
  ⟨uniqueKeys_of_nodup (by decide +kernel), uniqueKeys_of_nodup (by decide +kernel),by decide +kernel⟩

private def resultMatch (right : TermKey) : EqualityMatch :=
  ⟨4,3,2,0,1,0,0,0,0,x,right⟩
private theorem stagedXZ : Staged residentGraph 8 0 2 := by
  refine ⟨.op 1 [],resultMatch z,?_⟩
  simp [stagePorts,ports,present,resultMatch,residentGraph]
private theorem stagedXX : Staged residentGraph 9 0 0 := by
  refine ⟨.op 1 [],resultMatch x,?_⟩
  simp [stagePorts,ports,present,resultMatch,residentGraph]

/-- x=y and y=z issue x=z, merging both supports. There is a genuine
Transform firing from a realizable finite store with these exact rows. -/
theorem distinct_commit : ∃ s after w,
    Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action Fact) label
      (transRule residentGraph.ops 3 0 1 tag p q 8 w) s after ∧
    bag after = bag s - ↑(inputs (.trans 0 1 8 tag) 3) +
      ↑([Sum.inl (.cursor 4),.inl (.theoremRow 3 ⟨[0,1,2],8,[2,6,8]⟩),
        .inr (.issued 3 .trans [0,1] tag)] : List Fact) := by
  obtain ⟨s,hs⟩ := snapshot_exists residentGraph source (.trans 0 1 8 tag) 3
  obtain ⟨w,after,ok⟩ := (trans_iff hs p q).mpr
    ⟨rfl,rfl,0,1,2,by decide +kernel,by decide +kernel,stagedXZ⟩
  have result : HOLNativePhysical.conclusion p q 8 = ⟨[0,1,2],8,[2,6,8]⟩ := by
    simp only [HOLNativePhysical.conclusion,HOLNativeInference.canonicalSet,p,q,List.mergeSort_eq_insertionSort]
    decide +kernel
  refine ⟨s,after,w,ok,?_⟩
  rw [← result]
  exact effect (reads:=transReads residentGraph.ops 0 1 p q 8 w) ok

theorem double_commit : ∃ s after w,
    Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step (GroundAtomEffects.action Fact) label
      (transRule residentGraph.ops 3 2 2 tag self self 9 w) s after ∧
    bag after = bag s - ↑(inputs (.trans 2 2 9 tag) 3) +
      ↑([Sum.inl (.cursor 4),.inl (.theoremRow 3 ⟨[0],9,[2]⟩),
        .inr (.issued 3 .trans [2,2] tag)] : List Fact) := by
  obtain ⟨s,hs⟩ := snapshot_exists residentGraph source (.trans 2 2 9 tag) 3
  obtain ⟨w,after,ok⟩ := repeated_parent hs (p:=self) rfl (by decide +kernel) stagedXX
  have result : HOLNativePhysical.conclusion self self 9 = ⟨[0],9,[2]⟩ := by
    simp only [HOLNativePhysical.conclusion,HOLNativeInference.canonicalSet,self,List.mergeSort_eq_insertionSort]
    decide +kernel
  refine ⟨s,after,w,ok,?_⟩
  rw [← result]
  exact effect (reads:=transReads residentGraph.ops 2 2 self self 9 w) ok

theorem swapped_inputs_refused : ∃ s : Store Fact, Snapshot residentGraph (fun i => source[i]?) s (.trans 1 0 8 tag) 3 ∧
    ¬ Allowed residentGraph 3 1 0 tag q p 8 s := by
  obtain ⟨s,hs⟩ := snapshot_exists residentGraph source (.trans 1 0 8 tag) 3
  exact ⟨s,hs,bad_middle hs (l:=1) (m:=2) (m':=0) (r:=1) (by decide +kernel) (by decide +kernel) (by decide)⟩

theorem wrong_candidate_refused : ∃ s : Store Fact, Snapshot residentGraph (fun i => source[i]?) s (.trans 0 1 9 tag) 3 ∧
    ¬ Allowed residentGraph 3 0 1 tag p q 9 s := by
  obtain ⟨s,hs⟩ := snapshot_exists residentGraph source (.trans 0 1 9 tag) 3
  exact ⟨s,hs,wrong_result hs (l:=0) (m:=1) (r:=2) (l':=0) (r':=0)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)⟩

theorem assume_closed : ∃ s : Store Fact, AssumeAllowed residentGraph 3 0 tag s := by
  obtain ⟨s,hs⟩ := snapshot_exists residentGraph source (.assume 0 tag) 3
  exact ⟨s,(assume_iff hs).mpr (by decide +kernel)⟩

theorem assume_function_refused : ∃ s : Store Fact, Snapshot residentGraph (fun i => source[i]?) s (.assume 3 tag) 3 ∧
    ¬ AssumeAllowed residentGraph 3 3 tag s := by
  obtain ⟨s,hs⟩ := snapshot_exists residentGraph source (.assume 3 tag) 3
  refine ⟨s,hs,?_⟩
  rw [assume_iff hs]
  decide +kernel

/-- The native builder can allocate the final application. Without its row
the resident publication rule has no such witness; after allocation the
literal spine used by the rule is available. -/
private def beforeFresh : Graph := {residentGraph with terms := residentGraph.terms.take 8}
private def afterFresh : Graph := {residentGraph with terms := residentGraph.terms.take 9}

theorem fresh_boundary :
    (mkEq beforeFresh 0 2).map (fun gi => (gi.2,gi.1.terms.size)) = some (8,9) ∧
    ¬ Staged beforeFresh 8 0 2 ∧ Staged afterFresh 8 0 2 := by
  refine ⟨by decide +kernel,?_,?_⟩
  · intro stage
    have observed := staged_closed stage
    have missing : closedB beforeFresh 8 = false := by decide +kernel
    simp [missing] at observed
  · refine ⟨.op 1 [],resultMatch z,?_⟩
    simp [stagePorts,ports,present,resultMatch,afterFresh,residentGraph]

end Controls

#print axioms staged_mkEq
#print axioms trans_published
#print axioms trans_iff
#print axioms trans_resident_iff
#print axioms assume_issue
#print axioms Controls.distinct_commit
#print axioms Controls.double_commit
#print axioms Controls.wrong_candidate_refused

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePhysicalTrans
