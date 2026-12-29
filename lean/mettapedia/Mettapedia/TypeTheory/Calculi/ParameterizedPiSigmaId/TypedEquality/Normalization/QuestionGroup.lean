module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.QuestionTelescope

/-!
# Several dependent observations under one interpretation

Only the observation has a binary tree shape. Each input and result
remains in the original context. This includes a single leaf whose
term, head or result is itself a pair.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionTelescope.Group

variable {H : Type} {n m : Nat}

inductive Shape where
  | inputs (k : Nat)
  | alongside (p q : Shape)

structure Reading (H : Type) (n : Nat) where
  head : Tm H n
  args : List (Tm H n)
  domains : List (Tm H n)
  result : Tm H n
  count : domains.length = args.length

inductive Grouped (H : Type) (n : Nat) where
  | one (c : Reading H n)
  | both (x y : Grouped H n)

namespace Grouped

def entries : Grouped H n → List (Reading H n)
  | .one c => [c]
  | .both l r => l.entries ++ r.entries

def shape : Grouped H n → Shape
  | .one c => .inputs c.args.length
  | .both l r => .alongside l.shape r.shape

def terms (read : Reading H n → Tm H n) : Grouped H n → Tm H n
  | .one c => read c
  | .both l r => .pair (l.terms read) (r.terms read)

def source := terms (H := H) (n := n) (fun c => appSpine c.head c.args)
def heads := terms (H := H) (n := n) Reading.head
def report := terms (H := H) (n := n) (fun c => pack c.domains c.result)

end Grouped


/-- The head port is redundant for uniqueness. The request tells
where to stop splitting applications, the report how to read their
already instantiated domains. -/
theorem faithful [DecidableEq H] {x y : Grouped H n}
    (cut : x.shape = y.shape) (call : x.source = y.source)
    (out : x.report = y.report) : x = y := by
  induction x generalizing y with
  | one a =>
    cases y with
    | both => contradiction
    | one b =>
      change Shape.inputs a.args.length = Shape.inputs b.args.length at cut
      have len := Shape.inputs.inj cut
      change appSpine a.head a.args = appSpine b.head b.args at call
      change pack a.domains a.result = pack b.domains b.result at out
      have first : Split (appSpine a.head a.args) a.args.length [] a.head a.args :=
        split_iff.mpr ⟨rfl,rfl⟩
      have second : Split (appSpine a.head a.args) a.args.length [] b.head b.args :=
        split_iff.mpr ⟨len.symm,call⟩
      obtain ⟨head,args⟩ := first.unique second
      have decode : unpack a.args.length (pack a.domains a.result) = some (a.domains,a.result) :=
        unpack_iff.mpr ⟨a.count,rfl⟩
      have same : unpack a.args.length (pack a.domains a.result) = some (b.domains,b.result) :=
        unpack_iff.mpr ⟨b.count.trans len.symm,out⟩
      obtain ⟨domains,result⟩ := Prod.mk.inj (Option.some.inj (decode.symm.trans same))
      cases a; cases b; congr
  | both l r left right =>
    cases y with
    | one => contradiction
    | both s t =>
      obtain ⟨a,b⟩ := Shape.alongside.inj cut
      obtain ⟨c,d⟩ := Tm.pair.inj call
      obtain ⟨e,f⟩ := Tm.pair.inj out
      exact congrArg₂ Grouped.both (left a c e) (right b d f)


variable {openPi : Tm H n → Tm H n → Tm H (n+1) → Prop}
    {checks has : Tm H n → Tm H n → Prop}

inductive Observations (has : Tm H n → Tm H n → Prop)
    (openPi : Tm H n → Tm H n → Tm H (n+1) → Prop)
    (checks : Tm H n → Tm H n → Prop) :
    Tm H n → Shape → Tm H n → Tm H n → Prop where
  | ask {t k f r} : Observe has openPi checks t k f r →
      Observations has openPi checks t (.inputs k) f r
  | both {t v q p f g r s} :
      Observations has openPi checks t q f r →
      Observations has openPi checks v p g s →
      Observations has openPi checks (.pair t v) (.alongside q p) (.pair f g) (.pair r s)

def Reading.Valid (c : Reading H n) (has : Tm H n → Tm H n → Prop)
    (openPi : Tm H n → Tm H n → Tm H (n+1) → Prop)
    (checks : Tm H n → Tm H n → Prop) :=
  ∃ A, has c.head A ∧ Questions openPi checks A c.args c.domains c.result

theorem submit (b : Grouped H n)
    (all : ∀ c ∈ b.entries, c.Valid has openPi checks) :
    Observations has openPi checks b.source b.shape b.heads b.report := by
  induction b with
  | one c =>
    obtain ⟨A,ty,path⟩ := all c List.mem_cons_self
    exact .ask ⟨c.args,A,c.domains,c.result,split_iff.mpr ⟨rfl,rfl⟩,ty,path,rfl⟩
  | both x y left right =>
    exact .both (left fun c h => all c (List.mem_append_left _ h))
      (right fun c h => all c (List.mem_append_right _ h))


theorem recover {t q f r}
    (seen : Observations has openPi checks t q f r) :
    ∃ b : Grouped H n, b.source = t ∧ b.shape = q ∧ b.heads = f ∧ b.report = r ∧
      ∀ c ∈ b.entries, c.Valid has openPi checks := by
  induction seen with
  | @ask t k f r step =>
    obtain ⟨xs,A,ds,U,cut,ty,path,rfl⟩ := step
    obtain ⟨rfl,rfl⟩ := split_iff.mp cut
    refine ⟨.one ⟨f,xs,ds,U,path.length⟩,rfl,rfl,rfl,rfl,?_⟩
    intro c member
    simp only [Grouped.entries,List.mem_singleton] at member
    subst c
    exact ⟨A,ty,path⟩
  | both _ _ left right =>
    obtain ⟨x,rfl,rfl,rfl,rfl,l⟩ := left
    obtain ⟨y,rfl,rfl,rfl,rfl,h⟩ := right
    refine ⟨.both x y,rfl,rfl,rfl,rfl,?_⟩
    intro c member
    exact (List.mem_append.mp member).elim (l c) (h c)

/-- Batch admission is equivalent to separate admission at this
one interpretation, with no change of the written conclusions. -/
theorem valid_iff [DecidableEq H] (b : Grouped H n) :
    Observations has openPi checks b.source b.shape b.heads b.report ↔
      ∀ c ∈ b.entries, c.Valid has openPi checks := by
  refine ⟨fun h => ?_,submit b⟩
  obtain ⟨x,call,cut,_,out,valid⟩ := recover h
  rwa [← faithful cut call out]

theorem regroup [DecidableEq H] {a b : Grouped H n}
    (same : a.entries = b.entries) :
    Observations has openPi checks a.source a.shape a.heads a.report ↔
    Observations has openPi checks b.source b.shape b.heads b.report := by
  rw [valid_iff,valid_iff,same]


/-- Untagged syntax is insufficient even when both length checks
are met. This assertion concerns raw ports, not type formation. -/
theorem shape_matters (f g A B : Tm H n) :
    let l : Grouped H n := .one ⟨f,[],[],A,rfl⟩
    let r : Grouped H n := .one ⟨g,[],[],B,rfl⟩
    let single : Grouped H n := .one ⟨.pair f g,[],[],.pair A B,rfl⟩
    let together := Grouped.both l r
    single.source = together.source ∧ single.heads = together.heads ∧
    single.report = together.report ∧ single.shape ≠ together.shape ∧
    single.entries.length ≠ together.entries.length :=
  ⟨rfl,rfl,rfl,nofun,by change 1 ≠ 2; decide⟩

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.QuestionTelescope.Group
