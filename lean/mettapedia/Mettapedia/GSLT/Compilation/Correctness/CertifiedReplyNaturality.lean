module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveReplies

/-!
# Exactly when native query agreement retains proof tags

Assume alignment of candidate slots, before the receiving query
filters them. Native reply agreement then suffices precisely when
the source query contributes equally often at candidates whose
tuples coincide after translation. The condition is local to the
queried rows and it allows collisions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive

open Mettapedia.OSLF.MeTTaIL Syntax
open Paths (Mode)

namespace Image

variable {m n o : Mode} (f : Image m n) (g : Image n o)

def origin (x : Origin m) : Origin n := x.map fun p => (f.send p.1,p.2)
def tuple (t : List Pattern) : List Pattern := t.map f.change.image.plan.term
def candidate (x : Candidate m) : Candidate n := (f.origin x.1,f.tuple x.2)
def tagged (x : Tagged m) : Tagged n :=
  (x.1,f.origin x.2.1,f.change.image.reply x.2.2)

theorem origin_comp (x : Origin m) :
    (f.comp g).origin x = g.origin (f.origin x) := by
  cases x <;> simp [origin,send_comp]

theorem candidate_comp (x : Candidate m) :
    (f.comp g).candidate x = g.candidate (f.candidate x) := by
  simp only [candidate,origin_comp,tuple,List.map_map]
  rfl

theorem tagged_comp (x : Tagged m) :
    (f.comp g).tagged x = g.tagged (f.tagged x) := by
  simp only [tagged,origin_comp,
    show (f.comp g).change.image = f.change.image.comp g.change.image from rfl,
    AuthoredStages.Derived.Ordered.Native.Image.reply_comp]

theorem tagged_id (x : Tagged m) : identity.tagged x = x := by
  obtain ⟨i,_ | ⟨p,j⟩,r⟩ := x <;>
    simp [tagged,origin,send_id,show (identity (m := m)).change.image =
      AuthoredStages.Derived.Ordered.Native.Image.identity from rfl,
      AuthoredStages.Derived.Ordered.Native.Image.reply_id]

def previous (q : Query) (x : Candidate m) :=
  (q.block x.2).map f.change.image.reply

def following (r : Query) (x : Candidate m) :=
  r.block (f.tuple x.2)

theorem sent_trace (q : Query) (i : Nat) (xs : List (Candidate m)) :
    (Fibres.trace Prod.fst (fun x => q.block x.2) i xs).map f.tagged =
      Fibres.trace (fun x => f.origin x.1) (f.previous q) i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [Fibres.trace,List.map_append,ih,Fibres.trace,previous,List.map_map,List.map_map]
    rfl

theorem received_trace (r : Query) (i : Nat) (xs : List (Candidate m)) :
    Fibres.trace Prod.fst (fun x => r.block x.2) i (xs.map f.candidate) =
      Fibres.trace (fun x => f.origin x.1) (f.following r) i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,Fibres.trace,ih,Fibres.trace]
    rfl

end Image

variable {A B C : Catalog} {f : Image A.mode B.mode} {g : Image B.mode C.mode}
    {ps : List (Record A.mode)} {q r s : Query}

def Aligned (A B : Catalog) (f : Image A.mode B.mode) (ps : List (Record A.mode))
    (q r : Query) :=
  B.candidates (ps.map f.send) r = (A.candidates ps q).map f.candidate

/-- All candidate slots are aligned if the built-ins commute at
the submitted requests and the selected name is reflected among
the current authored rows. No injectivity on other names is needed. -/
theorem Carries.align (ok : Carries A B f ps)
    {x y : List Pattern} (source : q.offer = some x) (target : r.offer = some y)
    (label : r.name = f.change.image.relation q.name)
    (builtin : Engine.builtinRelationTuples B.source.language r.name y =
      (Engine.builtinRelationTuples A.source.language q.name x).map f.tuple)
    (reflect : ∀ a ∈ A.rows ps, f.change.image.relation a.1.1.head = r.name → a.1.1.head = q.name) :
    Aligned A B f ps q r := by
  have selected : ((A.rows ps).map f.row).filter (fun a => a.1.1.head == r.name) =
      ((A.rows ps).filter (fun a => a.1.1.head == q.name)).map f.row := by
    rw [List.filter_map]
    apply congrArg (List.map f.row)
    apply List.filter_congr
    intro a mem
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply,beq_iff_eq]
    exact ⟨reflect a mem,fun e => (congrArg f.change.image.relation e).trans label.symm⟩
  simp only [Aligned,Catalog.candidates,source,target,ok.rows,builtin,selected,List.map_append,List.map_map]
  rfl

theorem Aligned.factor (left : Aligned A B f ps q r) :
    Aligned A C (f.comp g) ps q s ↔ Aligned B C g (ps.map f.send) r s := by
  have send : (f.comp g).send = g.send ∘ f.send := funext (f.send_comp g)
  have map : (f.comp g).candidate = g.candidate ∘ f.candidate := funext (f.candidate_comp g)
  unfold Aligned at *
  rw [left,List.map_map,List.map_map,send,map]

def Uniform (A B : Catalog) (f : Image A.mode B.mode) (ps : List (Record A.mode))
    (q : Query) :=
  ∀ x ∈ A.candidates ps q, ∀ y ∈ A.candidates ps q, f.tuple y.2 = f.tuple x.2 →
    (q.block y.2).length = (q.block x.2).length

def Ordinary (A B : Catalog) (f : Image A.mode B.mode) (ps : List (Record A.mode))
    (q r : Query) :=
  (A.plain ps q).map f.change.image.reply = B.plain (ps.map f.send) r

def Preserved (A B : Catalog) (f : Image A.mode B.mode) (ps : List (Record A.mode))
    (q r : Query) :=
  (A.replies ps q).map f.tagged = B.replies (ps.map f.send) r

theorem Preserved.factor (left : Preserved A B f ps q r) :
    Preserved A C (f.comp g) ps q s ↔ Preserved B C g (ps.map f.send) r s := by
  have send : (f.comp g).send = g.send ∘ f.send := funext (f.send_comp g)
  have tag : (f.comp g).tagged = g.tagged ∘ f.tagged := funext (f.tagged_comp g)
  unfold Preserved at *
  rw [← left,List.map_map,List.map_map,send,tag]

theorem Aligned.exact (slots : Aligned A B f ps q r) :
    Preserved A B f ps q r ↔ Ordinary A B f ps q r ∧ Uniform A B f ps q := by
  let xs := A.candidates ps q
  let key := fun x : Candidate A.mode => f.tuple x.2
  have source : Fibres.Visible key AuthoredStages.Derived.Ordered.Native.Reply.tuple xs (f.previous q) := by
    intro x _ b seen
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp seen
    exact congrArg f.tuple (Query.tuple h)
  have target : Fibres.Visible key AuthoredStages.Derived.Ordered.Native.Reply.tuple xs (f.following r) :=
    fun _ _ _ h => Query.tuple h
  have uniform : ∀ x ∈ xs, Fibres.UniformAt key xs (f.following r) x := by
    intro x _ y _ same
    exact congrArg (fun t => (r.block t).length) same
  have plain : Ordinary A B f ps q r ↔
      xs.flatMap (f.previous q) = xs.flatMap (f.following r) := by
    rw [Ordinary,← A.erased,← B.erased,Catalog.replies,Catalog.replies,slots,f.received_trace,
      Fibres.plain,Fibres.plain,List.map_flatMap]
    rfl
  have widths : Uniform A B f ps q ↔ ∀ x ∈ xs, Fibres.UniformAt key xs (f.previous q) x := by
    simp only [Uniform,xs,key,Fibres.UniformAt,Image.previous,List.length_map]
  unfold Aligned at slots
  rw [Preserved,Catalog.replies,Catalog.replies,slots,f.sent_trace,f.received_trace,plain,widths]
  exact Fibres.lift_iff _ _ source target uniform

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive
