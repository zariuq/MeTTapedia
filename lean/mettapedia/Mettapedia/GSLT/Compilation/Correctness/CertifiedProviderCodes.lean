module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedNumericEnumeration

/-!
# Ordered provider rows on codes

A root receipt computes its own answer. The checker cannot use an
external guess about its declaration. The returned list retains the
original indices in the submitted batch, even when some submissions
fail or multiple proofs of one tuple succeed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL Syntax
open EngineCoded (stringBEq)
open EngineCoded.Schematic (mapOf bindOf TuplesComputable)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

scoped instance : Coded Answer := ⟨fun a => code (a.head,a.tuple)⟩
scoped instance : Coded Origin := ⟨fun a => code (a.position,a.receipt)⟩
scoped instance : Coded Row := ⟨fun r => code (r.toAnswer,r.origin)⟩

def labels (f : Family) := f.headers.map (·.name)

def conclusion (rs : Table) (p : Receipt) : Option Fact :=
  if (packet p).1 = 0 then none
  else rs[(packet p).2.1]?.bind fun r => invoke (packet p).2.2.1 0 r.2.1

def answer (g : Gate) (rs : Table) (names : List String) (p : Receipt) : Option Answer :=
  (conclusion rs p).bind fun j =>
    if verify g rs ((0,[],j),p) then names[j.1]?.map fun h => ⟨h,j.2⟩
    else none

theorem conclusion_eq (f : Family) (p : Receipt) :
    conclusion (table f) p = (f.conclude p).map (fact f) := by
  cases p with
  | hyp => rfl
  | rule i vs ds =>
    simp only [Family.conclude,conclusion,packet,Nat.one_ne_zero,↓reduceIte,
      table,List.getElem?_map]
    cases f.rules[i]? with
    | none => rfl
    | some r => exact read_call f vs [] r.conclusion

theorem answer_eq (f : Family) (p : Receipt) :
    answer f.gate (table f) (labels f) p = f.check p := by
  rw [answer,conclusion_eq,Family.check]
  cases f.conclude p with
  | none => rfl
  | some j =>
    simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,Option.pure_def]
    have eq : verify f.gate (table f) ((0,[],fact f j),p) =
        (f.replay (f.root j) p).isSome := Bool.eq_iff_iff.mpr (verify_iff f (f.root j) p)
    rw [eq]
    cases f.replay (f.root j) p with
    | none => rfl
    | some d =>
      simp only [Option.isSome_some,↓reduceIte,labels,fact,List.getElem?_map,
        List.getElem?_eq_getElem j.1.isLt]
      rfl

theorem conclusion_computable : CodeComputable₂ conclusion := by
  have p : CodeComputable fun z : Table × Receipt => packet z.2 := packet_computable.comp snd
  refine (CodeComputable.ite (nat_eq (fst.comp p) (const 0)) option_none
    (bindOf (fun z r => invoke (packet z.2).2.2.1 0 r.2.1) (element fst (fst.comp (snd.comp p)))
      (invoke_computable.comp (pair ((fst.comp (snd.comp (snd.comp p))).comp fst)
        (pair (const 0) (fst.comp (snd.comp snd))))))).of_eq ?_
  intro z
  simp only [conclusion,decide_eq_true_eq]

theorem make_answer : CodeComputable₂ Answer.mk := ⟨_root_.id,Computable.id,fun _ => rfl⟩
theorem make_origin : CodeComputable₂ Origin.mk := ⟨_root_.id,Computable.id,fun _ => rfl⟩
theorem make_row : CodeComputable₂ Row.mk := ⟨_root_.id,Computable.id,fun _ => rfl⟩

theorem head_computable : CodeComputable fun x : Row => x.head := by
  have row : CodeComputable fun x : Row => (x.toAnswer,x.origin) := ⟨_,Computable.id,fun _ => rfl⟩
  have out : CodeComputable fun x : Answer => (x.head,x.tuple) := ⟨_,Computable.id,fun _ => rfl⟩
  exact fst.comp (out.comp (fst.comp row))

theorem tuple_computable : CodeComputable fun x : Row => x.tuple := by
  have row : CodeComputable fun x : Row => (x.toAnswer,x.origin) := ⟨_,Computable.id,fun _ => rfl⟩
  have out : CodeComputable fun x : Answer => (x.head,x.tuple) := ⟨_,Computable.id,fun _ => rfl⟩
  exact snd.comp (out.comp (fst.comp row))

theorem indexed : CodeComputable fun ps : List Receipt => ps.zipIdx := by
  refine (list_zipWith (combine := fun _ p n => (p,n)) (.hyp 0) 0 CodeComputable.id
    (list_range (list_length CodeComputable.id)) snd).of_eq ?_
  intro ps
  rw [List.zipIdx_eq_zip_range',List.range_eq_range']
  rfl

variable {ι : Type} [Coded ι]

theorem answer_computable {g : ι → Gate} (guards : GateComputable g) :
    CodeComputable fun z : ι × Table × List String × Receipt =>
      answer (g z.1) z.2.1 z.2.2.1 z.2.2.2 := by
  let Input := ι × Table × List String × Receipt
  let result := fun (z : Input) (j : Fact) =>
    if verify (g z.1) z.2.1 ((0,[],j),z.2.2.2) then
      z.2.2.1[j.1]?.map (fun h => Answer.mk h j.2)
    else none
  have rule : CodeComputable fun z : Input => z.2.1 := fst.comp snd
  have p : CodeComputable fun z : Input => z.2.2.2 := snd.comp (snd.comp snd)
  exact bindOf result (conclusion_computable.comp (pair rule p))
    (CodeComputable.ite ((verify_computable guards).comp (pair (fst.comp fst)
      (pair (rule.comp fst) (pair (pair (const 0) (pair list_nil snd)) (p.comp fst)))))
      (mapOf (fun z h => Answer.mk h z.2.2)
        (element (fst.comp (snd.comp (snd.comp fst))) (fst.comp snd))
        (make_answer.comp (pair snd (snd.comp (snd.comp fst))))) option_none)

variable {f : ι → Family} (guards : GateComputable fun i => (f i).gate)
    (rs : CodeComputable fun i => table (f i)) (names : CodeComputable fun i => labels (f i))

include guards rs names

theorem check_computable : CodeComputable fun z : ι × Receipt => (f z.1).check z.2 :=
  ((answer_computable guards).comp (pair fst (pair (rs.comp fst) (pair (names.comp fst) snd)))).of_eq
    fun _ => answer_eq _ _

omit guards rs names in
private theorem recorded {fn : ι × Receipt → Option Answer} (issue : CodeComputable fn) :
    CodeComputable fun z : ι × List Receipt =>
      z.2.zipIdx.filterMap (fun x => (fn (z.1,x.1)).map fun a => Row.mk a ⟨x.2,x.1⟩) := by
  let Input := (ι × List Receipt) × Receipt × Nat
  have check : CodeComputable fun z : Input => fn (z.1.1,z.2.1) :=
    issue.comp (pair (fst.comp fst) (fst.comp snd))
  have origin : CodeComputable fun z : Input => Origin.mk z.2.2 z.2.1 :=
    make_origin.comp (pair (snd.comp snd) (fst.comp snd))
  have both : CodeComputable fun z : Input × Answer => Row.mk z.2 ⟨z.1.2.2,z.1.2.1⟩ :=
    (make_row.comp (pair snd (origin.comp fst))).of_eq fun _ => rfl
  have item : CodeComputable fun z : Input =>
      (fn (z.1.1,z.2.1)).map fun a => Row.mk a ⟨z.2.2,z.2.1⟩ :=
    (mapOf (fun (z : Input) a => Row.mk a ⟨z.2.2,z.2.1⟩) check (both.of_eq fun _ => rfl)).of_eq fun _ => rfl
  have indices : CodeComputable fun z : ι × List Receipt => z.2.zipIdx := indexed.comp snd
  exact (list_filterMap
    (image := fun (z : ι × List Receipt) (p : Receipt × Nat) =>
      (fn (z.1,p.1)).map (fun a => Row.mk a ⟨p.2,p.1⟩)) indices (item.of_eq fun _ => rfl)).of_eq fun _ => rfl

theorem rows_computable :
    CodeComputable fun z : ι × List Receipt => (f z.1).rows z.2 :=
  (recorded (check_computable guards rs names)).of_eq fun _ => rfl

theorem provider_computable :
    TuplesComputable fun z : ι × List Receipt => (f z.1).provider z.2 :=
  list_map (image := fun _ (x : Row) => x.tuple)
    (list_filter (test := fun (z : (ι × List Receipt) × String × List Pattern) (r : Row) => r.head == z.2.1)
      ((rows_computable guards rs names).comp fst)
      (stringBEq.comp (pair (head_computable.comp snd) (fst.comp (snd.comp fst)))))
    (tuple_computable.comp snd)

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric
