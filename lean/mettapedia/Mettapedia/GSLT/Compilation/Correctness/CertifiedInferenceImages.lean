module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedProvider

/-!
# Moving a receipt between authored judgment families

An interpretation chooses a receiving site for each inference and an
ordered operational image for the rules that use the answers. Its test
reconstructs the translated tree at the chosen sites. At every node it
compares the context, hypotheses, conclusion and arity. Premise order,
assumption positions and the abstraction widths of the arguments are
observable. The test does not search for an unrelated target proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.TypeTheory.JudgmentDerivation (Algebra interpret)
open AuthoredStages.Derived.Ordered

/-- A position in the hypothesis telescope or a position in the list
of selected inferences. The arities delimit the trees in preorder. -/
structure Visit where
  position : Nat ⊕ Nat
  arity : Nat
  depth : Nat
  hypotheses : List Answer
  conclusion : Answer
  deriving DecidableEq, Repr

structure Reading where
  output : Answer
  visits : List Visit
  deriving DecidableEq, Repr

namespace Family

variable (f : Family)

def visits : Algebra f.system where
  Carrier _ := List Visit
  conclude := fun {q} r sub =>
    let pos := (f.layout.site r).map id Fin.val
    let here : Visit := ⟨pos,f.layout.count r,q.vars,q.hyps.map f.row,f.row q.concl⟩
    here :: (List.ofFn fun i => sub (f.layout.port r i)).flatten

def inspect (p : Receipt) : Option Reading := do
  let j ← f.conclude p
  let d ← f.replay (f.root j) p
  return ⟨f.row j,interpret f.visits d⟩

theorem output (p : Receipt) :
    (f.inspect p).map Reading.output = f.check p := by
  simp [inspect,check,Option.map_bind]

theorem inspect_iff (p : Receipt) (a : Reading) :
    f.inspect p = some a ↔
      ∃ (j : f.J) (d : f.Evidence (f.root j)),
        f.conclude p = some j ∧ f.replay (f.root j) p = some d ∧
        f.row j = a.output ∧ interpret f.visits d = a.visits := by
  obtain ⟨out,vs⟩ := a
  simp only [inspect,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨j,seen,d,proof,eq⟩
    exact ⟨j,d,seen,proof,Reading.mk.inj eq⟩
  · rintro ⟨j,d,seen,proof,rfl,rfl⟩
    exact ⟨j,seen,d,proof,rfl⟩

end Family

structure Change where
  image : Native.Image
  inference : Nat → Nat
  formal : String → String := id

namespace Change

def identity : Change := ⟨.identity,id,id⟩
def comp (f g : Change) : Change :=
  ⟨f.image.comp g.image,g.inference ∘ f.inference,g.formal ∘ f.formal⟩

variable (f g : Change)

def values (vs : Values) : Values :=
  vs.map fun (name,width,p) => (f.formal name,width,f.image.plan.term p)

mutual
def send : Receipt → Receipt
  | .hyp i => .hyp i
  | .rule i args ds => .rule (f.inference i) (f.values args) (forest ds)
def forest : List Receipt → List Receipt
  | [] => []
  | p :: ps => send p :: forest ps
end

def answer (x : Answer) : Answer :=
  ⟨f.image.relation x.head,x.tuple.map f.image.plan.term⟩

def visit (x : Visit) : Visit :=
  ⟨x.position.map id f.inference,x.arity,x.depth,x.hypotheses.map f.answer,f.answer x.conclusion⟩

def reading (x : Reading) : Reading :=
  ⟨f.answer x.output,x.visits.map f.visit⟩

def origin (o : Origin) : Origin := ⟨o.position,f.send o.receipt⟩

theorem values_id (vs : Values) : identity.values vs = vs := by
  simp [values,identity,Native.Image.identity,Plan.identity]

theorem values_comp (vs : Values) : (f.comp g).values vs = g.values (f.values vs) := by
  simp [values,List.map_map,Function.comp_def,comp,Native.Image.comp,Plan.comp]

mutual
theorem send_id : ∀ p : Receipt, identity.send p = p
  | .hyp _ => rfl
  | .rule i args kids => by rw [send,values_id,forest_id]; rfl
theorem forest_id : ∀ ps : List Receipt, identity.forest ps = ps
  | [] => rfl
  | p :: ps => by rw [forest,send_id,forest_id]
end

mutual
theorem send_comp : ∀ p : Receipt, (f.comp g).send p = g.send (f.send p)
  | .hyp _ => rfl
  | .rule i args kids => by rw [send,send,send,values_comp,forest_comp]; rfl
theorem forest_comp : ∀ ps : List Receipt, (f.comp g).forest ps = g.forest (f.forest ps)
  | [] => rfl
  | p :: ps => by rw [forest,forest,forest,send_comp,forest_comp]
end

theorem answer_id (x : Answer) : identity.answer x = x := by
  simp [answer,identity,Native.Image.identity,Plan.identity]

theorem answer_comp (x : Answer) : (f.comp g).answer x = g.answer (f.answer x) := by
  simp [answer,List.map_map,comp,Native.Image.comp,Plan.comp]

theorem visit_id (x : Visit) : identity.visit x = x := by
  simp [visit,show identity.answer = id from funext answer_id,show identity.inference = id from rfl]

theorem visit_comp (x : Visit) : (f.comp g).visit x = g.visit (f.visit x) := by
  simp only [visit,List.map_map,show (f.comp g).answer = g.answer ∘ f.answer from funext (answer_comp f g)]
  cases x.position <;> rfl

theorem reading_id (x : Reading) : identity.reading x = x := by
  simp [reading,answer_id,show identity.visit = id from funext visit_id]

theorem reading_comp (x : Reading) :
    (f.comp g).reading x = g.reading (f.reading x) := by
  simp only [reading,answer_comp,List.map_map,
    show (f.comp g).visit = g.visit ∘ f.visit from funext (visit_comp f g)]

theorem origin_comp (x : Origin) :
    (f.comp g).origin x = g.origin (f.origin x) := by
  simp [origin,send_comp]

end Change

def Related (m : Change) (A B : Family) (p : Receipt) :=
  ∃ x, A.inspect p = some x ∧ B.inspect (m.send p) = some (m.reading x)

def accepts (m : Change) (A B : Family) (p : Receipt) : Bool :=
  match A.inspect p with
  | none => false
  | some x => decide (B.inspect (m.send p) = some (m.reading x))

variable {m n : Change} {A B C : Family} {p : Receipt}

theorem accepts_iff : accepts m A B p ↔ Related m A B p := by
  unfold accepts Related
  cases h : A.inspect p <;> simp

theorem identity_iff : Related .identity A A p ↔ (A.check p).isSome := by
  rw [← A.output]
  simp [Related,Change.reading_id,Change.send_id,Option.isSome_iff_exists]

theorem Related.factor (left : Related m A B p) :
    Related (m.comp n) A C p ↔ Related n B C (m.send p) := by
  obtain ⟨x,seen,read⟩ := left
  simp [Related,seen,read,Change.send_comp,Change.reading_comp]

theorem Related.output (left : Related m A B p) :
    ∃ a, A.check p = some a ∧ B.check (m.send p) = some (m.answer a) := by
  obtain ⟨x,seen,read⟩ := left
  rw [← A.output,← B.output,seen,read]
  exact ⟨x.output,rfl,rfl⟩

theorem Related.visit (left : Related m A B p) {x : Reading} {i : Nat} {v : Visit}
    (seen : A.inspect p = some x) (here : x.visits[i]? = some v) :
    (B.inspect (m.send p)).bind (fun y => y.visits[i]?) = some (m.visit v) := by
  obtain ⟨y,read,ok⟩ := left
  obtain rfl := Option.some.inj (read.symm.trans seen)
  rw [ok,Option.bind_some,Change.reading,List.getElem?_map,here,Option.map_some]

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference
