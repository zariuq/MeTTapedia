module

public import Mettapedia.Languages.Lean.Spec.NestedListPolynomial
public import Mettapedia.Tools.Formats.Lean.KernelReadControls
public import Mettapedia.Validation.Lean.NestedRose
public import Mettapedia.Validation.Lean.NestedRoseControls
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Reading nested polynomials from the installed Lean declarations

Read the type and constructor telescopes independently of the records
to be checked. Starting at the empty environment, admit the ordinary
dependencies. Compute the copies, check the ordinary block and the public
interface, and recover the diagram of recursive fields. Compare every
public record in order, including all the recursor types and their rules.

Quotation obtains the inputs from the Lean environment. The kernel checks
the statements about those inputs by reduction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.NestedPolynomialReplay

open Mettapedia.Tools.Formats.Lean.KernelRead
open Mettapedia.Tools.Formats.Lean.KernelReadControls
open Mettapedia.Languages.Lean.Spec
open Nested.Polynomial

structure Example where
  dependencies : List BlockInput
  subject : BlockInput
  records : List _root_.Lean.ConstantInfo

/-- Only the original input data participate in computing an expansion. -/
def source (b : BlockInput) : Option InductDecl :=
  if b.isUnsafe then none else
    (readInduct b.levelParams b.numParams b.types b.levels).toOption

def dependency (b : BlockInput) : Option InductDecl :=
  if b.numNested = 0 then source b else none

def declarations (ds : List InductDecl) := ds.map (Check.Decl.inductDecl false)
def policy : AxiomPolicy := { allowedAxioms := some [] }

def state (ds : List InductDecl) := Check.Decl.state (declarations ds) ([],false,[])
def environment (ds : List InductDecl) := Check.envOf (state ds).1 (state ds).2.1
def meaning (ds : List InductDecl) :=
  Check.Decl.envs (declarations ds) (Check.envOf [] false,fun _ => False)

def recordList (x : Example) := x.records.mapM (fun c => (readConst c).toOption)

variable {K : Type} {n : Nat} (e : K ≃ Fin n) (g : Diagram K)

def replay (x : Example) (fuel : Nat) : Bool :=
  match x.dependencies.mapM dependency, source x.subject with
  | some ds, some d =>
    Check.checkDecls true .strictNeverZero policy fuel [] false [] (declarations ds) &&
      match Nested.check (environment ds) (state ds).2.2 ds d fuel with
      | .ok (.ok p) =>
        (p.copies.length == x.subject.numNested) &&
        (profile p.auxiliary == encode e g) &&
        (recordList x == some (Block.blockInfos (Nested.restore p) false))
      | _ => false
  | _, _ => false

/-- One successful replay includes admission from an empty environment,
exact record comparison and the table read in both coordinate systems. -/
structure Verified (x : Example) (fuel : Nat) (ds : List InductDecl)
    (d : InductDecl) (p : Nested.Expansion) : Prop where
  earlier : x.dependencies.mapM dependency = some ds
  subject : source x.subject = some d
  context : TypedEnvExt true .strictNeverZero policy (Check.envOf [] false,fun _ => False) (meaning ds)
  computed : Nested.check (environment ds) (state ds).2.2 ds d fuel = .ok (.ok p)
  checked : Nested.Checked true .strictNeverZero (meaning ds).1 (meaning ds).2 fuel d p
  count : p.copies.length = x.subject.numNested
  auxiliary : read e p.auxiliary = some g
  restored : read e (Nested.restore p) = some g
  records : recordList x = some (Block.blockInfos (Nested.restore p) false)

theorem replay_sound {x : Example} {fuel : Nat} (h : replay e g x fuel = true) :
    ∃ ds d p, Verified e g x fuel ds d p := by
  cases a : x.dependencies.mapM dependency with
  | none => simp [replay,a] at h
  | some ds =>
    cases b : source x.subject with
    | none => simp [replay,a,b] at h
    | some d =>
      simp only [replay,a,b,Bool.and_eq_true] at h
      obtain ⟨prior,final⟩ := h
      split at final
      · next p result =>
        simp only [Bool.and_eq_true,beq_iff_eq] at final
        obtain ⟨⟨count,found⟩,records⟩ := final
        have aux := (read_iff e p.auxiliary g).mpr found
        have ⟨ctx,eqs⟩ := Check.Decl.envs_state (declarations ds)
          (rcis := []) (q := false) (eqL := []) (eqs := fun _ => False) (fun _ h => nomatch h)
        have base := Check.checkDecls_sound (eqL := []) (eqs := fun _ => False) (fun _ h => nomatch h) prior
        have admitted := Nested.check_sound eqs result
        refine ⟨ds,d,p,a,b,base,result,?_,count,aux,(read_restore e p).trans aux,records⟩
        unfold meaning
        rw [ctx]
        exact admitted
      · contradiction

private theorem recorded {cis : List _root_.Lean.ConstantInfo} {out : List ConstInfo}
    (read : cis.mapM (fun c => (readConst c).toOption) = some out)
    {record : ConstInfo} (h : record ∈ out) :
    ∃ c ∈ cis, readConst c = .ok record := by
  induction cis generalizing out with
  | nil => cases read; contradiction
  | cons c cs ih =>
    rw [List.mapM_cons] at read
    obtain ⟨ci,first,tail⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨rest,others,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    rcases List.mem_cons.mp h with rfl | m
    · refine ⟨c,List.mem_cons_self,?_⟩
      cases h : readConst c with
      | error => rw [h] at first; cases first
      | ok v => rw [h] at first; exact congrArg Except.ok (Option.some.inj first)
    · obtain ⟨u,mem,hu⟩ := ih others m
      exact ⟨u,List.mem_cons_of_mem _ mem,hu⟩

/-- Every shape points into an installed recursor. Its corresponding
minor receives exactly one recursive result per position, in order. -/
theorem Verified.recursion {x : Example} {fuel ds src p} (v : Verified e g x fuel ds src p)
    (k : K) (s : Fin (g k).length) :
    let d := Nested.restore p
    let j := (e k).val
    (∃ ci ∈ x.records, readConst ci = .ok (Block.recInfo d false j)) ∧
    ∃ t c m, d.types[j]? = some t ∧ t.ctors[s.val]? = some c ∧
      d.ctors[m]? = some (j,c) ∧
      (⟨c.name,((g k).get s).length,rhs e d m c ((g k).get s)⟩ : RecRule) ∈ Block.recRules d j := by
  intro d j
  obtain ⟨t,c,m,ht,hc,slot,len,_,result⟩ := at_shape e v.restored k s
  constructor
  · have size : j < d.ntypes := (List.getElem?_eq_some_iff.mp ht).choose
    apply recorded v.records
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr size,rfl⟩)
  · refine ⟨t,c,m,ht,hc,slot,List.mem_map.mpr ⟨((j,c),m),
      List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr slot,by simp⟩,?_⟩⟩
    exact congrArg₂ (RecRule.mk c.name) len result

/-- The order on public declarations and the order on discovered helpers
are independent. The cardinality alone cannot identify the polynomial. -/
theorem Verified.distinct {x : Example} {fuel ds src p} (v : Verified e g x fuel ds src p)
    {other : Diagram K} (h : other ≠ g) :
    read e (Nested.restore p) ≠ some other :=
  fun eq => h (Option.some.inj (eq.symm.trans v.restored))

/-! ## Quoted inputs and independently specified diagrams -/

open NestedRose NestedRoseControls

def listInput : BlockInput := kernel_block% List

def rose : Example where
  dependencies := [listInput]
  subject := kernel_block% Rose
  records := [kernel_const% Rose, kernel_const% Rose.leaf, kernel_const% Rose.node,
    kernel_const% Rose.rec, kernel_const% Rose.rec_1]

def uniform : Example where
  dependencies := [kernel_block% Nat,listInput]
  subject := kernel_block% Uniform.Tm
  records := [kernel_const% Uniform.Tm, kernel_const% Uniform.Tm.leaf, kernel_const% Uniform.Tm.node,
    kernel_const% Uniform.Tm.rec, kernel_const% Uniform.Tm.rec_1]

def alternating : Example where
  dependencies := [listInput]
  subject := kernel_block% Mutual.EvenT
  records := [kernel_const% Mutual.EvenT, kernel_const% Mutual.OddT,
    kernel_const% Mutual.EvenT.node, kernel_const% Mutual.OddT.node,
    kernel_const% Mutual.EvenT.rec, kernel_const% Mutual.OddT.rec,
    kernel_const% Mutual.EvenT.rec_1, kernel_const% Mutual.EvenT.rec_2]

def composed : Example where
  dependencies := [listInput, kernel_block% Option, kernel_block% Prod]
  subject := kernel_block% Composed.T
  records := [kernel_const% Composed.T, kernel_const% Composed.T.node,
    kernel_const% Composed.T.rec, kernel_const% Composed.T.rec_1,
    kernel_const% Composed.T.rec_2, kernel_const% Composed.T.rec_3, kernel_const% Composed.T.rec_4]

def roseFields : Lists.Source (Fin 1) := fun _ => [[],[.inr 0]]

def roseOrder := numbering (Equiv.refl (Fin 1)) (Equiv.refl (Fin 1))

def alternatingFields : Lists.Source (Fin 2) := fun i => [[.inr i.rev]]

/-- EvenT first encounters a list of OddT. -/
def alternatingOrder := numbering (Equiv.refl (Fin 2)) (Fin.revPerm (n := 2))

def composedOrder := numbering (Equiv.refl (Fin 1)) (Equiv.refl (Fin 4))

/-- T → List (Option (T × List T)). Each intermediate family has its own
motive. The two list shapes have different element and tail targets. -/
def composedFields : Diagram (Fin 1 ⊕ Fin 4)
  | .inl _ => [[.inr 0]]
  | .inr ⟨0,_⟩ => [[],[.inr 1,.inr 0]]
  | .inr ⟨1,_⟩ => [[],[.inr 2]]
  | .inr ⟨2,_⟩ => [[.inl 0,.inr 3]]
  | .inr ⟨3,_⟩ => [[],[.inl 0,.inr 3]]

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem rose_replay : replay roseOrder (Lists.expanded roseFields) rose 32 := by
  decide +kernel

theorem uniform_replay : replay roseOrder (Lists.expanded roseFields) uniform 32 := by
  decide +kernel

theorem alternating_replay : replay alternatingOrder (Lists.expanded alternatingFields) alternating 32 := by
  decide +kernel

theorem composed_replay : replay composedOrder composedFields composed 32 := by
  decide +kernel

/-- Keeping the number of copies while exchanging the lists changes the theory. -/
theorem wrong_order :
    replay (numbering (Equiv.refl (Fin 2)) (Equiv.refl (Fin 2)))
      (Lists.expanded alternatingFields) alternating 32 = false := by
  decide +kernel

theorem changed_records :
    replay roseOrder (Lists.expanded roseFields) {rose with records := rose.records.reverse} 32 =
      false := by
  decide +kernel

theorem record_count :
    ([rose,uniform,alternating,composed].map fun x => x.records.length) = [5,5,8,7] ∧
    ([rose,uniform,alternating,composed].map fun x => x.records.length).sum = 25 := by
  decide +kernel

/-- Reusing the outer list for the product's second slot preserves
every constructor arity, yet changes the target of an induction hypothesis. -/
def wrongList : Diagram (Fin 1 ⊕ Fin 4)
  | .inr ⟨2,_⟩ => [[.inl 0,.inr 0]]
  | k => composedFields k

theorem wrong_list : replay composedOrder wrongList composed 32 = false := by
  decide +kernel

theorem composed_verified :
    ∃ ds d p, Verified composedOrder composedFields composed 32 ds d p :=
  replay_sound _ _ composed_replay

/-- The recursor on the product uses the second list as its second
recursive call, with all four helper families distinct. -/
theorem product_uses_inner_list :
    ∃ ds d p, Verified composedOrder composedFields composed 32 ds d p ∧
      let out := Nested.restore p
      ∃ t c m, out.types[3]? = some t ∧ t.ctors[0]? = some c ∧
        out.ctors[m]? = some (3,c) ∧
        (⟨c.name,2,rhs composedOrder out m c [.inl 0,.inr 3]⟩ : RecRule) ∈ Block.recRules out 3 := by
  obtain ⟨ds,d,p,ok⟩ := composed_verified
  exact ⟨ds,d,p,ok,(ok.recursion _ _ (.inr 2) ⟨0,by decide⟩).2⟩

end Mettapedia.Validation.Lean.NestedPolynomialReplay
