module

public import Mettapedia.Languages.MeTTa.Relay.SignatureFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.ContextualSubstitutionEquality

/-!
# Comparing programs through definitions, respecting opacity

The interface checks the written clients before any substitution. Then
each transparent slot receives its checked body, interpreted using
the older slots. A sealed slot stays a variable, with its type updated
to use the same interpretation. Thus an opaque theorem can mention
a transparent program without revealing the proof of that theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.TransparentComparison

open Mettapedia.Languages.MeTTa.Relay.SignatureFormation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization

variable {s t v : Frame} {Q : Rules Tower.Head}

structure Reading (s : Frame) where
  size : Nat
  target : Ctx Tower.Head size
  assign : Sub Tower.Head s.size size

def Reading.initial (s : Frame) : Reading s :=
  ⟨s.size, s.context, ids⟩

def Reading.Valid (Q : Rules Tower.Head) (r : Reading s) : Prop :=
  CtxFormed Q r.target ∧ SubstMor Q s.context r.target r.assign

theorem Reading.initial_valid (ok : CtxFormed Q s.context) :
    (initial s).Valid Q :=
  ⟨ok,TypedEquality.SubstMor.identity _⟩

def Reading.add (r : Reading s) (b : Binding) (A term : Tm Tower.Head s.size) :
    Reading (s.add b.name A) :=
  if b.opaqueBody then
    ⟨r.size + 1,.snoc r.target (subst r.assign A), liftSub r.assign⟩
  else
    ⟨r.size,r.target,consSub (subst r.assign term) r.assign⟩

theorem Reading.add_valid {r : Reading s} (ok : r.Valid Q) (b : Binding)
    {A term : Tm Tower.Head s.size} (ty : IsType Q s.context A)
    (value : Typed Q s.context term A) : (r.add b A term).Valid Q := by
  unfold add
  split
  · obtain ⟨u,hu,h⟩ := ty
    exact ⟨.snoc ok.1 ⟨u,hu,h.substitute ok.2⟩,ok.2.lift A⟩
  · exact ⟨ok.1,TypedEquality.SubstMor.cons ok.2 A (value.substitute ok.2)⟩

variable {r : Reading s} {b : Binding} {A w : Tm Tower.Head s.size}

/-- The public interpretation of an opaque slot is independent of
its body. Even the type of the slot can depend on earlier definitions. -/
theorem sealed (closed : b.opaqueBody = true) (w' : Tm Tower.Head s.size) :
    r.add b A w = r.add b A w' := by simp [Reading.add,closed]

/-- Every public definition has exactly its instantiated value at
the new position. -/
theorem exposed (openBody : b.opaqueBody = false) :
    r.add b A w =
      ⟨r.size,r.target,consSub (subst r.assign w) r.assign⟩ := by
  simp [Reading.add,openBody]

inductive Expand (Q : Rules Tower.Head) : (s : Frame) → Reading s →
    List Binding → (t : Frame) → Reading t → Prop where
  | nil {s : Frame} {r : Reading s} : Expand Q s r [] s r
  | cons {s : Frame} {r : Reading s} {b : Binding} {bs : List Binding} {B z : ATm Tower.Head s.size}
      {u : Tower.Head} {v : Frame} {out : Reading v} :
      resolve s.names b.name = none →
      readSource s b.type = some B → readSource s b.value = some z →
      ATyped Q s.context B (.head u) → Q.isUniverse u →
      ATyped Q s.context z B.erase →
      Expand Q (s.add b.name B.erase) (r.add b B.erase z.erase) bs v out →
      Expand Q s r (b::bs) v out

variable {bs : List Binding} {out : Reading v}

theorem Expand.library (h : Expand Q s r bs v out) :
    Library Q s (bs.map Item.definition) v := by
  induction h with
  | nil => exact .nil
  | cons fresh ty body B hu z _ ih =>
    exact .cons (Issued.intro fresh ty body B hu z) ih

theorem Expand.valid (h : Expand Q s r bs v out) (start : r.Valid Q) :
    out.Valid Q := by
  induction h with
  | nil => exact start
  | cons _ _ _ B hu z _ ih =>
    exact ih (Reading.add_valid start _ ⟨_,hu,B.erase⟩ z.erase)

/-- Two blocks may use different opaque proofs. The names, interfaces,
and bodies of the public computations must still coincide. -/
def SameInterface (a b : Binding) : Prop :=
  a.name = b.name ∧ a.type = b.type ∧ a.opaqueBody = b.opaqueBody ∧
  (a.opaqueBody = false → a.value = b.value)

/-- With both libraries validated, replacing opaque proofs changes
neither the client context nor the full substitution used to compare
programs. A proof that fails to check gets no such guarantee. -/
theorem Expand.independent {cs : List Binding} {dest : Reading t}
    (one : Expand Q s r bs v out) (two : Expand Q s r cs t dest)
    (same : List.Forall₂ SameInterface bs cs) :
    (⟨v,out⟩ : Sigma Reading) = ⟨t,dest⟩ := by
  induction one generalizing cs t with
  | nil => cases same; cases two; rfl
  | @cons s r a as' B z u v out fresh ty body _ _ _ _ ih =>
    cases cs with
    | nil => cases same
    | cons b cs =>
      have ⟨heads,tails⟩ : SameInterface a b ∧ List.Forall₂ SameInterface as' cs := by
        cases same; constructor <;> assumption
      cases two with
      | @cons _ _ _ _ B' z' _ _ _ _ ty' body' _ _ _ more =>
        rcases a with ⟨name,T,term,visible⟩
        rcases b with ⟨name',T',term',visible'⟩
        simp only [SameInterface] at heads
        obtain ⟨rfl,rfl,rfl,keep⟩ := heads
        have eq := Option.some.inj (ty.symm.trans ty')
        subst B'
        refine ih ?_ tails
        cases visible
        · specialize keep rfl
          subst term'
          have eq := Option.some.inj (body.symm.trans body')
          subst z'
          exact more
        · simpa only [Reading.add, ite_true] using more

/-- The two sources are checked with annotated domains. The
calculation concerns their indicated inhabitants, not just the type. -/
structure Comparison where
  left : ATm Nat 0
  right : ATm Nat 0
  type : ATm Nat 0

def Agrees (Q : Rules Tower.Head) (s : Frame) (r : Reading s) (c : Comparison) : Prop :=
  Supported Q s ⟨c.type,c.left⟩ ∧ Supported Q s ⟨c.type,c.right⟩ ∧
  ∃ x y A, read s.names c.left.erase = some x ∧ read s.names c.right.erase = some y ∧
    read s.names c.type.erase = some A ∧
    Equal Q r.target (subst r.assign x) (subst r.assign y) (subst r.assign A)

/-- A further interpretation can supply values for opaque slots.
It may not change how an earlier transparent slot was instantiated. -/
theorem Agrees.specialize {c : Comparison} {m : Nat} {Γ : Ctx Tower.Head m}
    {σ : Sub Tower.Head r.size m} (ok : Agrees Q s r c) (env : SubstMor Q r.target Γ σ) :
    ∃ x y A, read s.names c.left.erase = some x ∧ read s.names c.right.erase = some y ∧
      read s.names c.type.erase = some A ∧
      Equal Q Γ (subst (subComp σ r.assign) x) (subst (subComp σ r.assign) y)
        (subst (subComp σ r.assign) A) := by
  obtain ⟨_,_,x,y,A,l,k,u,h⟩ := ok
  exact ⟨x,y,A,l,k,u,by simpa only [subst_subComp] using h.substitute env⟩

end Mettapedia.Languages.MeTTa.Relay.TransparentComparison
