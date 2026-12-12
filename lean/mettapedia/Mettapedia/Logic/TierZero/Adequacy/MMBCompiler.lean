module

public import Mettapedia.Logic.TierZero.Adequacy.MMBTransport
public import Mettapedia.Languages.MM0.Formats.MMB.HeapGrowth

/-! Correctness of the MMB compiler on its concrete proof graphs. Heap
addresses keep the row that published the original cell; the linear
execution dependency and the heap dependency may both cite earlier rows. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.MMBTransport
open Mettapedia.Languages.MM0.Formats.MMB
open TierZero.Scoped
namespace Compiler

def node (p : Program) (r : Row) : TierZero.Node (presentation (theory p)) :=
  (.applyRule (r.rule,r.claim),[],r.parents.map Kid.node)
def claims (p : Program) (rs : Array Row) : List (Sequent (theory p)) :=
  rs.toList.map (fun r => ([],r.claim))
def Issued (p : Program) (rs : Array Row) : Prop :=
  TierZero.run (P := presentation (theory p)) [] [] (rs.toList.map (node p)) = some (claims p rs)

private theorem push_claims (p : Program) (rs : Array Row) (row : Row) :
    claims p (rs.push row) = claims p rs ++ [([],row.claim)] := by simp [claims]

private theorem earlier {xs : List α} {i : Nat} {x : α} (atIndex : xs[i]? = some x) (ys : List α) :
    (xs ++ ys)[i]? = some x :=
  (List.getElem?_append_left (List.getElem?_eq_some_iff.mp atIndex).choose).trans atIndex

private theorem issued_push (p : Program) (rs : Array Row) (r : Row) (ps : List Fact)
    (prior : Issued p rs) (rule : instanceOf p r.rule = some (ps,r.claim))
    (refs : discharge (P := presentation (theory p)) (lookup [] (claims p rs))
      (ps.map ([],·)) (r.parents.map Kid.node) = true) : Issued p (rs.push r) := by
  unfold Issued
  rw [Array.toList_push,List.map_append,TierZero.run_append (P := presentation (theory p)),prior,push_claims]
  simp [TierZero.run,node,presentation,theory,rule,under,refs,List.map_map,Function.comp_def]

structure Good (p : Program) (pc : Nat) (q : Builder) (saved : List Elem) : Prop where
  rows : Issued p q.rows
  root : (claims p q.rows)[q.root]? = some ([],.checkpoint pc q.result)
  size : q.owners.size = saved.length
  owner : ∀ (i a : Nat) (e : Elem), q.owners[i]? = some a → saved[i]? = some e →
    (claims p q.rows)[a]? = some ([],Fact.slot i e)

private theorem publish_good (p : Program) (pc : Nat) (q : Builder) (saved todo : List Elem)
    (good : Good p pc q saved) (heap : q.result.heap = saved ++ todo) :
    Good p pc (publishSlots pc q todo) (saved ++ todo) := by
  induction todo generalizing saved q with
  | nil => simpa [publishSlots] using good
  | cons e rest ih =>
    let r : Row := ⟨.publish pc q.result q.owners.size,.slot q.owners.size e,[q.root]⟩
    let q' : Builder := {q with owners := q.owners.push q.rows.size,rows := q.rows.push r}
    have entry : q.result.heap[q.owners.size]? = some e := by simp [heap,good.size]
    have rule : instanceOf p r.rule = some ([.checkpoint pc q.result],r.claim) := by simp [r,instanceOf,entry]
    have next : Good p pc q' (saved ++ [e]) := by
      constructor
      · apply issued_push p _ r _ good.rows rule
        simp [r,TierZero.discharge,TierZero.lookup,good.root]
      · simpa [q',push_claims] using earlier good.root [([],r.claim)]
      · simp [q',good.size]
      · intro i a v own old
        by_cases lt : i < saved.length
        · have lo : i < q.owners.size := by simpa [good.size] using lt
          have ho : q.owners[i]? = some a := by simpa [q',Array.getElem?_push,lo,Nat.ne_of_lt lo] using own
          have hv : saved[i]? = some v := (List.getElem?_append_left lt).symm.trans old
          simpa [q',push_claims] using earlier (good.owner i a v ho hv) [([],r.claim)]
        · have bound := (List.getElem?_eq_some_iff.mp old).choose
          have idx : i = saved.length := by simp at bound; omega
          subst i
          have addr : a = q.rows.size := by
            change (q.owners.push q.rows.size)[saved.length]? = some a at own
            rw [← good.size,Array.getElem?_push] at own
            simpa using own.symm
          simp at old
          subst v
          rw [addr]
          simp [q',claims,r,good.size]
    change Good p pc (publishSlots pc q' rest) (saved ++ e :: rest)
    rw [← List.singleton_append,← List.append_assoc]
    exact ih q' _ next (by simpa [q'] using heap)

private theorem initial_good (p : Program) : Good p 0 (start p) p.initial.heap := by
  let q : Builder := ⟨⟨#[⟨.start,.checkpoint 0 p.initial,[]⟩],0,p.initial⟩,#[]⟩
  have g : Good p 0 q [] := by
    constructor
    · simp [Issued,claims,node,q,TierZero.run,theory,presentation,instanceOf,TierZero.discharge]
    · rfl
    · rfl
    · simp [q]
  simpa [start,q] using publish_good p 0 q [] p.initial.heap g rfl

private theorem published_result (pc : Nat) (q : Builder) (es : List Elem) :
    (publishSlots pc q es).result = q.result := by
  induction es generalizing q with
  | nil => rfl
  | cons _ rest ih => exact ih _

private theorem readback_publish (pc : Nat) (q : Builder) (es : List Elem) :
    readback (publishSlots pc q es).toArtifact = readback q.toArtifact := by
  induction es generalizing q with
  | nil => rfl
  | cons e rest ih =>
    rw [publishSlots,ih]; simp [readback]

private theorem advance_good (p : Program) (pc : Nat) (q : Builder) (cmd : ProofCmd) (post : MachineState)
    (g : Good p pc q q.result.heap) (fetch : p.code[pc]? = some cmd)
    (exec : machineStep p.tables p.mode q.result cmd = some post) :
    ∃ r, advance p pc cmd q = some r ∧ r.result = post ∧ Good p (pc+1) r post.heap ∧
      readback r.toArtifact = readback q.toArtifact ++ [cmd] := by
  obtain ⟨extra,hx⟩ := step_heap_growth exec
  let finish (refs : List Nat) (rs : List Fact)
      (inputs : readSlots q.result cmd = some rs)
      (parents : discharge (P := presentation (theory p)) (lookup [] (claims p q.rows))
         ((Fact.checkpoint pc q.result :: rs).map ([],·)) ((q.root :: refs).map Kid.node) = true) :=
    (show ∃ r, r = publishSlots (pc+1)
      {q with rows := q.rows.push ⟨.advance pc q.result cmd,.checkpoint (pc+1) post,q.root :: refs⟩,
              root := q.rows.size,result := post} (post.heap.drop q.owners.size) ∧
      r.result = post ∧ Good p (pc+1) r post.heap ∧ readback r.toArtifact = readback q.toArtifact ++ [cmd] from by
      let row : Row := ⟨.advance pc q.result cmd,.checkpoint (pc+1) post,q.root :: refs⟩
      let q' : Builder := {q with rows := q.rows.push row,root := q.rows.size,result := post}
      have checked : instanceOf p row.rule = some (.checkpoint pc q.result :: rs,row.claim) := by
        simp [row,instanceOf,fetch,exec,inputs]
      have next : Good p (pc+1) q' q.result.heap := by
        constructor
        · exact issued_push p _ row _ g.rows checked parents
        · simp [q',claims,row]
        · exact g.size
        · intro i a e aAt hAt
          simpa [q',push_claims] using earlier (g.owner i a e aAt hAt) [([],row.claim)]
      have suffix : post.heap.drop q.owners.size = extra := by simp [hx,g.size]
      refine ⟨publishSlots (pc+1) q' extra,by simp [q',row,suffix],published_result (pc+1) q' extra,?_,?_⟩
      · simpa only [← hx] using publish_good p (pc+1) q' q.result.heap extra next hx
      · rw [readback_publish]; simp [q',row,readback])
  cases cmd with
  | ref i =>
    cases h : q.result.heap[i]? with
    | none => simp [machineStep,step,h] at exec
    | some e =>
      have lt : i < q.owners.size := by rw [g.size]; exact (List.getElem?_eq_some_iff.mp h).choose
      let a := q.owners[i]
      have own : q.owners[i]? = some a := Array.getElem?_eq_getElem lt
      have gate := g.owner i a e own h
      obtain ⟨r,rep,ok⟩ := finish [a] [.slot i e] (by simp [readSlots,h])
        (by simp [TierZero.discharge,TierZero.lookup,g.root,gate])
      exact ⟨r,by simp [advance,own,exec,rep],ok⟩
  | _ =>
    obtain ⟨r,rep,ok⟩ := finish [] [] rfl (by simp [TierZero.discharge,TierZero.lookup,g.root])
    exact ⟨r,by simp [advance,exec,rep],ok⟩

private theorem advance_result (p : Program) (pc : Nat) (q r : Builder) (cmd : ProofCmd)
    (ok : advance p pc cmd q = some r) : machineStep p.tables p.mode q.result cmd = some r.result := by
  cases cmd with
  | ref i =>
    cases h : q.owners[i]? with
    | none => simp [advance,h] at ok
    | some a =>
      cases step : machineStep p.tables p.mode q.result (.ref i) with
      | none => simp [advance,h,step] at ok
      | some post =>
        simp only [advance,h,step,Option.bind_some,pure,bind,Option.some.injEq] at ok
        subst r
        simp [published_result]
  | _ =>
    cases step : machineStep p.tables p.mode q.result _ with
    | none => simp [advance,step] at ok
    | some post =>
      simp [advance,step] at ok
      subst r
      simp [published_result]

private theorem run_of_compile (p : Program) (xs : List ProofCmd) (pc : Nat) (q : Builder) (a : Artifact)
    (ok : compileFrom p pc q xs = some a) :
    Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode q.result xs = some a.result := by
  induction xs generalizing pc q with
  | nil => cases ok; rfl
  | cons c cs ih =>
    obtain ⟨r,h,tail⟩ := Option.bind_eq_some_iff.mp ok
    have executed := advance_result p pc q r c h
    change (machineStep p.tables p.mode q.result c).bind _ = _
    rw [executed,Option.bind_some]
    exact ih _ _ tail

private theorem compile_suffix (p : Program) (xs : List ProofCmd) (pc : Nat) (q : Builder) (out : MachineState)
    (g : Good p pc q q.result.heap) (suffix : p.code.drop pc = xs)
    (ok : Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode q.result xs = some out) :
    ∃ a, compileFrom p pc q xs = some a ∧ a.result = out ∧
      Issued p a.rows ∧ (claims p a.rows)[a.root]? = some ([],Fact.checkpoint (pc+xs.length) out) ∧
      readback a = readback q.toArtifact ++ xs := by
  induction xs generalizing pc q with
  | nil =>
    cases ok
    exact ⟨q.toArtifact,rfl,rfl,g.rows,by simpa using g.root,by simp⟩
  | cons c cs ih =>
    obtain ⟨post,step,tail⟩ := Option.bind_eq_some_iff.mp ok
    have fetch : p.code[pc]? = some c := calc
      _ = (p.code.drop pc)[0]? := by rw [List.getElem?_drop,Nat.add_zero]
      _ = (c :: cs)[0]? := congrArg (fun l : List ProofCmd => l[0]?) suffix
      _ = some c := rfl
    have rest : p.code.drop (pc+1) = cs := by simpa using congrArg (List.drop 1) suffix
    obtain ⟨r,emitted,result,good,code⟩ := advance_good p pc q c post g fetch step
    rw [← result] at good tail
    obtain ⟨a,compiled,fin,rows,root,commands⟩ := ih _ _ good rest tail
    exact ⟨a,by simp [compileFrom,emitted,compiled],fin,rows,by simpa [Nat.add_assoc,Nat.add_comm 1] using root,
      by simp [commands,code,List.append_assoc]⟩

/-- Successful source execution produces a concrete accepted certificate on each
machine. Inverting the generated rows recovers the submitted instruction stream. -/
theorem compile_iff_run (p : Program) (out : MachineState) :
    (∃ a, compile p = some a ∧ a.result = out ∧ dag p a = true ∧ flat p a = true ∧
       frames p a = true ∧ readback a = p.code) ↔
      Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode p.initial p.code = some out := by
  have init : (start p).result = p.initial := published_result ..
  constructor
  · rintro ⟨a,compiled,rfl,_⟩
    simpa [init] using run_of_compile p p.code 0 (start p) a compiled
  · intro run
    have good := initial_good p
    rw [← init] at run
    have g : Good p 0 (start p) (start p).result.heap := init.symm ▸ good
    obtain ⟨a,compiled,rfl,rows,root,read⟩ := compile_suffix p p.code 0 _ _ g (by simp) run
    have initial_read : readback (start p).toArtifact = [] := by
      unfold start; rw [readback_publish]; rfl
    have accepted : dag p a = true := by
      change TierZero.run (P := presentation (theory p)) [] [] (graph p a) = some (claims p a.rows) at rows
      unfold dag Scoped.checkGraph check
      rw [rows]
      exact decide_eq_true (by simpa [lookup] using root)
    exact ⟨a,compiled,rfl,accepted,by rwa [flat_eq_dag],by rwa [frames_eq_dag],by simpa [initial_read] using read⟩

/-- An invalid source stream cannot receive any artifact from the compiler. -/
theorem compile_refusal (p : Program) : compile p = none ↔
    Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode p.initial p.code = none := by
  constructor
  · intro no
    cases h : Mettapedia.Languages.MM0.Formats.MMB.run p.tables p.mode p.initial p.code with
    | none => rfl
    | some s => obtain ⟨a,yes,_⟩ := (compile_iff_run p s).mpr h; simp [no] at yes
  · intro no
    cases h : compile p with
    | none => rfl
    | some a =>
      have init : (start p).result = p.initial := published_result ..
      have yes := run_of_compile p p.code 0 (start p) a h
      rw [init,no] at yes
      contradiction

theorem compiled_certificate (p : Program) (a : Artifact) (built : compile p = some a) :
    dag p a = true ∧ flat p a = true ∧ frames p a = true ∧ readback a = p.code := by
  have init : (start p).result = p.initial := published_result ..
  have source := run_of_compile p p.code 0 (start p) a built
  rw [init] at source
  obtain ⟨b,hb,_,checks⟩ := (compile_iff_run p a.result).mpr source
  have same := Option.some.inj (built.symm.trans hb)
  exact same ▸ checks

#print axioms compile_iff_run
#print axioms compile_refusal
#print axioms compiled_certificate

end Compiler
end Mettapedia.Logic.TierZero.Adequacy.MMBTransport
