module

import all Init.Prelude

public import Mettapedia.Languages.MeTTa.Relay.PartialTransparency
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.WrittenInstantiation

/-!
# An interface whose later domains use earlier computations

A frame records name resolution. The context in which a domain must
actually be checked is the target of the current reading. For instance
`Scalar := Nat` can precede a declaration with domain
`Id Scalar zero zero`, ill formed for an arbitrary type named Scalar.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.DependentInterface

open SignatureFormation TransparentComparison PartialTransparency
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization

variable {s v t : Frame} {Q : Rules Tower.Head} {p r : Reading s}
    {bs cs : List Binding} {out : Reading v}

structure Entry where
  name : DeclName
  type : ATm Nat 0
  body : Option (ATm Nat 0)

def present (use : DeclName → Bool) (b : Binding) : Entry :=
  ⟨b.name, b.type, if (restrict use b).opaqueBody then none else some b.value⟩

def Domain (Q : Rules Tower.Head) (r : Reading s) (A : ATm Tower.Head s.size) :=
  ∃ u, Q.isUniverse u ∧ ATyped Q r.target (ATm.through r.assign A) (.head u)

def At (Q : Rules Tower.Head) (r : Reading s) (x A : ATm Tower.Head s.size) :=
  ATyped Q r.target (ATm.through r.assign x) (subst r.assign A.erase)

/-- The receiving library supplies typed implementations even for
opaque entries. The next domain can refer to an earlier definition. -/
inductive Admits (Q : Rules Tower.Head) : (s : Frame) → Reading s →
    List Binding → (t : Frame) → Reading t → Prop where
  | nil {s : Frame} {r : Reading s} : Admits Q s r [] s r
  | cons {s : Frame} {r : Reading s} {b : Binding} {bs : List Binding}
      {A z : ATm Tower.Head s.size} {v : Frame} {out : Reading v} :
      resolve s.names b.name = none →
      readSource s b.type = some A → readSource s b.value = some z →
      Domain Q r A → At Q r z A →
      Admits Q (s.add b.name A.erase) (r.add b A.erase z.erase) bs v out →
      Admits Q s r (b::bs) v out

theorem Domain.formed {A : ATm Tower.Head s.size} (h : Domain Q r A) :
    IsType Q r.target (subst r.assign A.erase) := by
  obtain ⟨u,yes,typed⟩ := h
  exact ⟨u,yes,by simpa only [ATm.erase_through] using typed.erase⟩

theorem Admits.formed (block : Admits Q s r bs v out) (start : CtxFormed Q r.target) :
    CtxFormed Q out.target := by
  induction block with
  | nil => exact start
  | @cons _ _ b _ _ _ _ _ _ _ _ dom _ _ ih =>
    apply ih
    obtain ⟨_,_,_,opaqueFlag⟩ := b
    cases opaqueFlag
    · exact start
    exact .snoc start dom.formed

/-- All old blocks whose bodies checked even before interpreting
any definitions are included. -/
theorem of_expand (old : Expand Q s r bs v out) (start : r.Valid Q) :
    Admits Q s r bs v out := by
  induction old with
  | nil => exact .nil
  | cons fresh ty read dom hu value _ ih =>
    refine .cons fresh ty read ⟨_,hu,dom.through start.2⟩ (value.through start.2) ?_
    exact ih (Reading.add_valid start _ ⟨_,hu,dom.erase⟩ value.erase)

abbrev State := Sigma Reading

def enter (s : Frame) (p : Reading s) (e : Entry) : Option State := do
  guard (resolve s.names e.name).isNone
  let A ← readSource s e.type
  let next := s.add e.name A.erase
  match e.body with
  | none => return ⟨next, ⟨p.size+1, .snoc p.target (subst p.assign A.erase), liftSub p.assign⟩⟩
  | some body =>
    let z ← readSource s body
    return ⟨next, ⟨p.size, p.target, consSub (subst p.assign z.erase) p.assign⟩⟩

def scan (initial : State) (entries : List Entry) : Option State :=
  entries.foldlM (fun v e => enter v.1 v.2 e) initial

theorem enter_present (use : DeclName → Bool) {b : Binding}
    {A z : ATm Tower.Head s.size} (fresh : resolve s.names b.name = none)
    (dom : readSource s b.type = some A) (body : readSource s b.value = some z) :
    enter s p (present use b) =
      some ⟨s.add b.name A.erase, p.add (restrict use b) A.erase z.erase⟩ := by
  cases h : (restrict use b).opaqueBody <;>
    simp [enter, present, Reading.add, h, fresh, dom, body] <;> rfl

theorem interpreted (use : DeclName → Bool) (block : Admits Q s r bs v out)
    (first : Factors Q p r) :
    ∃ client : Reading v, scan ⟨s,p⟩ (bs.map (present use)) = some ⟨v,client⟩ ∧
      Factors Q client out := by
  induction block with
  | nil => exact ⟨p,rfl,first⟩
  | @cons s r b bs A z v out fresh dom read _ body _ ih =>
    have value : Typed Q r.target (subst r.assign z.erase) (subst r.assign A.erase) := by
      simpa only [ATm.erase_through] using body.erase
    obtain ⟨client, yes, factors⟩ := ih (first.add use b A.erase z.erase value)
    refine ⟨client, ?_, factors⟩
    simp only [scan, List.map_cons, List.foldlM_cons, enter_present use fresh dom read] at yes ⊢
    exact yes

/-- The caller's written annotations remain in the term being
checked; the definitions inserted at its names are semantic values. -/
def Checked (Q : Rules Tower.Head) (r : Reading s) (client : Claim) :=
  ∃ A x, readSource s client.type = some A ∧ readSource s client.term = some x ∧
    Domain Q r A ∧ At Q r x A

theorem supply {client : Claim} (env : Factors Q p r) (src : Checked Q p client) :
    Checked Q r client := by
  obtain ⟨σ,typed,assign⟩ := env
  obtain ⟨A,x,dom,body,⟨u,level,formed⟩,ok⟩ := src
  refine ⟨A,x,dom,body,⟨u,level,?_⟩,?_⟩
  · simpa only [ATm.through_comp,assign,subst] using formed.through typed
  · unfold At at ok ⊢
    simpa only [ATm.through_comp,subst_subComp,assign] using ok.through typed

/-- Only the interface itself crosses the edit. The recipient checks
its block using the body-dependent domains of that same recipient. -/
theorem reuse (use : DeclName → Bool) {dest : Reading t} {client : Claim}
    (record : scan ⟨s,r⟩ (bs.map (present use)) = some ⟨v,out⟩)
    (impl : Admits Q s r cs t dest)
    (agree : cs.map (present use) = bs.map (present use))
    (ok : Checked Q out client) : Checked Q dest client := by
  obtain ⟨target, actual, link⟩ := interpreted use impl (.refl Q r)
  apply supply link
  rw [agree, record] at actual
  let property : State → Prop := fun state => Checked Q state.2 client
  exact (congrArg property (Option.some.inj actual)).mp ok

open NumbersWithIdentity
open ExecutableWrittenChecking (SourceContext)

def plain : {n : Nat} → Ctx Tower.Head n → SourceContext Tower.Head n
  | _, .nil => .nil
  | _, .snoc Γ A => .snoc (plain Γ) (.ofTm A)

theorem plain_erase {n : Nat} (Γ : Ctx Tower.Head n) : (plain Γ).erase = Γ := by
  induction Γ <;> simp [plain, SourceContext.erase, *]

/-- Supply the interpretation before running the existing annotated
checker. Failure is inconclusive, including exhaustion of fuel. -/
def accepts (l : Levels) (fuel : Nat) (r : Reading s) (x A : ATm Tower.Head s.size) :=
  ExecutableWrittenChecking.acceptsSource (setting l)
    (facts l) (roots l) (heads l) (algebra l) (formed l)
    (ExecutableNumbersWithIdentity.choices l) (ExecutableNumbersWithIdentity.reducer l)
    fuel (plain r.target) (ATm.through r.assign x) (ATm.through r.assign A)

theorem accepts_sound {l : Levels} {fuel : Nat} {x A : ATm Tower.Head s.size}
    (result : accepts l fuel r x A = true) :
    Domain (rules l) r A ∧ At (rules l) r x A := by
  unfold accepts at result
  obtain ⟨_,u,hu,dom⟩ := ExecutableWrittenChecking.acceptsSource_formation
    _ _ _ _ _ _ _ _ result
  have term := ExecutableWrittenChecking.acceptsSource_sound _ _ _ _ _ _ _ _ result
  rw [plain_erase] at dom term
  rw [ATm.erase_through] at term
  exact ⟨⟨u,hu,dom⟩,term⟩

def install (l : Levels) (fuel : Nat) : State → List Binding → Option State
  | current, [] => some current
  | ⟨s,r⟩, d::ds =>
    match resolve s.names d.name with
    | some _ => none
    | none =>
      match readSource s d.type, readSource s d.value with
      | some A, some x =>
        if accepts l fuel r x A then
          install l fuel ⟨s.add d.name A.erase,r.add d A.erase x.erase⟩ ds
        else none
      | _, _ => none

theorem install_sound {l : Levels} {fuel : Nat} (done : install l fuel ⟨s,r⟩ bs = some ⟨v,out⟩) :
    Admits (rules l) s r bs v out := by
  induction bs generalizing s with
  | nil => cases done; exact .nil
  | cons d ds ih =>
    rw [install] at done
    split at done <;> try contradiction
    rename_i fresh
    split at done <;> try contradiction
    rename_i A x ha hx
    split at done <;> try contradiction
    rename_i passed
    obtain ⟨dom,val⟩ := accepts_sound passed
    exact .cons fresh ha hx dom val (ih done)

def check (l : Levels) (fuel : Nat) (state : State) (claim : Claim) : Bool :=
  match readSource state.1 claim.type, readSource state.1 claim.term with
  | some A, some x => accepts l fuel state.2 x A
  | _, _ => false

theorem check_sound {l : Levels} {fuel : Nat} {client : Claim}
    (result : check l fuel ⟨s,r⟩ client = true) : Checked (rules l) r client := by
  unfold check at result
  split at result <;> try contradiction
  rename_i A x h k
  exact ⟨A,x,h,k,accepts_sound result⟩

def assess (l : Levels) (fuel : Nat) (initial : State) (signature : List Entry)
    (claim : Claim) : Bool :=
  match scan initial signature with
  | some view => check l fuel view claim
  | none => false

theorem transfer (use : DeclName → Bool) {dest : Reading t} {l : Levels} {fuel k : Nat} {client : Claim}
    (proposal : assess l fuel ⟨s,r⟩ (bs.map (present use)) client = true)
    (target : install l k ⟨s,r⟩ cs = some ⟨t,dest⟩)
    (same : cs.map (present use) = bs.map (present use)) :
    Checked (rules l) dest client := by
  unfold assess at proposal
  split at proposal <;> try contradiction
  rename_i state found
  cases state
  exact reuse use found (install_sound target) same (check_sound proposal)

namespace Controls

def base : State := ⟨Frame.empty, Reading.initial Frame.empty⟩
def levels : Levels := ⟨.const 0, .const 1, .const 2⟩
def num : ATm Nat 0 := .const `Nat
def z : ATm Nat 0 := .const `zero
def scalar : Binding := ⟨`Scalar,.head 0,num,false⟩
def proof : Binding := ⟨`e,.id (.const `Scalar) z z,.refl z,false⟩
def report (value : ATm Nat 0) : Binding := ⟨`report,num,value,false⟩
def use (name : DeclName) := decide (name = `Scalar)
def old := [scalar,proof,report z]
def revised := [scalar,proof,report (.app (.const `succ) z)]
def question : Claim := ⟨.sigma num (.id (.const `Nat) (.const `zero) (.const `zero)),
  .pair (.const `report) (.const `e)⟩

/-- Only the equation for Scalar is exposed. Withholding that equation
makes even formation of the next domain fail in this checker. -/
theorem projection :
    assess levels 96 base (old.map (present use)) question = true ∧
    assess levels 96 base (old.map (present fun _ => false)) question = false ∧
    (install levels 96 base old).isSome = true ∧
    (install levels 96 base revised).isSome = true ∧
    (install levels 96 base [scalar,{proof with value := z}]).isNone = true ∧
    (install levels 96 base [proof,scalar]).isNone = true := by
  decide +kernel

theorem after_change : ∃ (t : Frame) (dest : Reading t),
    Admits (rules levels) base.1 base.2 revised t dest ∧
    Checked (rules levels) dest question := by
  obtain ⟨⟨t,dest⟩,done⟩ := Option.isSome_iff_exists.mp projection.2.2.2.1
  refine ⟨t,dest,install_sound done,transfer use projection.1 done ?_⟩
  rfl

end Controls

end Mettapedia.Languages.MeTTa.Relay.DependentInterface
