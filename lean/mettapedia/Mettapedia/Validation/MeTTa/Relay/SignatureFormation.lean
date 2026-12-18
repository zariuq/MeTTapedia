module

public import Mettapedia.Languages.MeTTa.Relay.SignatureFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity

/-!
# Replay of dependent type and constructor declarations

The formation proof for the current telescope is threaded through the
reader. Every field is checked in that telescope, not by accepting a
universe guessed by the sender. The budget limits proof discovery,
not the size of the signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.SignatureFormation

open Mettapedia.Languages.MeTTa.Relay
open Mettapedia.Languages.MeTTa.Relay.SignatureFormation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open ConstructorFormation InductionArticle NumbersWithIdentity

structure ReviewOptions where
  fuel : Nat
  levels : Levels

variable {n : Nat} (config : ReviewOptions)

local notation "R" => NumbersWithIdentity.rules config.levels
local notation "S₀" => NumbersWithIdentity.setting config.levels

def formation (Γ : Ctx Tower.Head n) (valid : CtxFormed R Γ)
    (a : Tm Tower.Head n) : Option (PLift (IsType R Γ a)) := do
  let inferred ← ExecutableWrittenChecking.synth S₀ (facts _) (roots _) (heads _)
    (algebra _) (NumbersWithIdentity.formed config.levels) (ExecutableNumbersWithIdentity.choices config.levels)
    (ExecutableNumbersWithIdentity.reducer config.levels) config.fuel Γ valid (.ofTm a)
  let result ← ExecutableWrittenChecking.asType S₀ (facts _) (roots _) (heads _)
    (ExecutableNumbersWithIdentity.reducer config.levels) config.fuel Γ valid (.ofTm a) inferred
  return ⟨⟨result.1,result.2.down.1,by
      have typed := result.2.down.2.erase
      rw [ATm.erase_ofTm] at typed
      exact typed⟩⟩

theorem isSort (i : Nat) : (R).isUniverse (sortAt i) :=
  LevelTower.IsUniverse.sort _

def small (i : Nat) (Γ : Ctx Tower.Head n) (valid : CtxFormed R Γ)
    (a : Tm Tower.Head n) : Option (PLift (Typed R Γ a (.head (sortAt i)))) := do
  let checked ← ExecutableWrittenChecking.check S₀ (facts _) (roots _) (heads _)
    (algebra _) (NumbersWithIdentity.formed config.levels) (ExecutableNumbersWithIdentity.choices config.levels)
    (ExecutableNumbersWithIdentity.reducer config.levels) config.fuel Γ valid (.ofTm a) (.head (sortAt i))
      (IsType.head_of_universe (S := S₀) (isSort config i))
  return ⟨by
      have typed := checked.down.erase
      rw [ATm.erase_ofTm] at typed
      exact typed⟩

def telescope (i : Nat) :
    (p d : Nat) → {n : Nat} → (Γ : Ctx Tower.Head n) → CtxFormed R Γ →
      (t : Tm Tower.Head n) → Option (PLift (Sized R (sortAt i) p d Γ t))
  | 0,0,_,Γ,h,t => do
    let tail ← small config i Γ h t
    return ⟨.target tail.down⟩
  | 0,d+1,_,Γ,h,.pi a b => do
    let field ← small config i Γ h a
    let rest ← telescope i 0 d (.snoc Γ a) (.snoc h ⟨_,isSort config i,field.down⟩) b
    return ⟨.field field.down rest.down⟩
  | p+1,d,_,Γ,h,.pi a b => do
    let domain ← formation config Γ h a
    let rest ← telescope i p d (.snoc Γ a) (.snoc h domain.down) b
    return ⟨.parameter domain.down rest.down⟩
  | _,_,_,_,_,_ => none

/-- A negative size verdict requires a refutation. A failed search
for typing evidence alone cannot produce this verdict. -/
inductive Decision (P : Prop) : Type where
  | formed (proof : P)
  | tooLarge (refutation : ¬ P)
  | unresolved

def classify (i p d : Nat) (Γ : Ctx Tower.Head n) (h : CtxFormed R Γ)
    (t : Tm Tower.Head n) : Decision (Sized R (sortAt i) p d Γ t) :=
  if exceeds : i < storageFloor p d t then
    .tooLarge (storage_impossible h exceeds)
  else
    match telescope config i p d Γ h t with
    | some a => .formed a.down
    | none => .unresolved

/-- A structural disagreement is not a failure of conversion search. -/
inductive Stop where
  | clash (name : DeclName)
  | shape (name : DeclName)
  | unknown (owner : DeclName)
  | kind (name : DeclName)
  | fields (name : DeclName)
  | large (name : DeclName)
  | body (name : DeclName)
  | query
  deriving Repr

theorem nextNames {s t : Frame} {ρ : Ren s.size t.size}
    (seen : Keeps s.names t.names ρ) {x : DeclName} (fresh : resolve t.names x = none) :
    Keeps s.names (push t.names x) (fun i => (ρ i).succ) := by
  intro key a found
  have move := Keeps.extend fresh _ _ (seen key a found)
  rwa [rename_comp] at move

def constructors (i p : Nat) (origin : Frame) (formed : CtxFormed R origin.context) :
    (es : List Entry) → (s : Frame) → (ρ : Ren origin.size s.size) →
    CtxRen origin.context s.context ρ → Keeps origin.names s.names ρ →
    Except Stop {t : Frame // Rows R (sortAt i) p origin s es t}
  | [], s, _, _, _ => .ok ⟨s,.empty⟩
  | e::es, s, ρ, ren, kept =>
    if fresh : resolve s.names e.label = none then
      match bound : read origin.names e.body with
      | none => .error (.unknown e.label)
      | some T =>
        match classify config i p e.printed.length origin.context formed T with
        | .unresolved => .error (.fields e.label)
        | .tooLarge _ => .error (.large e.label)
        | .formed sized => do
          let more ← constructors i p origin formed es (s.add e.label (rename ρ T))
            (fun j => (ρ j).succ) (CtxRen.comp ren (CtxRen.wk _ _))
            (nextNames (s := origin) (t := s) kept fresh)
          return ⟨more.val,.next fresh bound sized ren kept more.property⟩
    else .error (.clash e.label)

def family (s : Frame) (valid : CtxFormed R s.context) (d : Article) :
    Except Stop {t : Frame // Family R s d t} :=
  if paths : verify d then
    if fresh : resolve s.names d.name = none then
      match level : ceiling d.kind, name : read s.names d.kind with
      | none,_ => .error (.shape d.name)
      | _,none => .error (.unknown d.name)
      | some i,some K =>
        match formation config s.context valid K with
        | none => .error (.kind d.name)
        | some ty => do
          let origin := s.add d.name K
          let result ← constructors config i d.params origin (.snoc valid ty.down)
            d.constructors origin idRen (CtxRen.id _) (by intro x t h; rwa [rename_id])
          return ⟨result.val,.intro ((verify_iff d).mp paths) fresh level name ty.down
            (isSort config i) result.property⟩
    else .error (.clash d.name)
  else .error (.shape d.name)

/-- Return only the type needed for the next binder at runtime.
The remaining data constitute the checked claim. -/
def judge (s : Frame) (valid : CtxFormed R s.context) (c : Claim) :
    Option { A : ATm Tower.Head s.size //
      ∃ term u, readSource s c.type = some A ∧ readSource s c.term = some term ∧
        ATyped R s.context A (.head u) ∧ (R).isUniverse u ∧ ATyped R s.context term A.erase } :=
  match readSource s c.type, readSource s c.term with
  | none, _ | _, none => none
  | some A, some term => do
    let inferred ← ExecutableWrittenChecking.synth S₀ (facts _) (roots _) (heads _)
      (algebra _) (NumbersWithIdentity.formed config.levels) (ExecutableNumbersWithIdentity.choices config.levels)
      (ExecutableNumbersWithIdentity.reducer config.levels) config.fuel s.context valid A
    let result ← ExecutableWrittenChecking.asType S₀ (facts _) (roots _) (heads _)
      (ExecutableNumbersWithIdentity.reducer config.levels) config.fuel s.context valid A inferred
    let checked ← ExecutableWrittenChecking.check S₀ (facts _) (roots _) (heads _)
      (algebra _) (NumbersWithIdentity.formed config.levels) (ExecutableNumbersWithIdentity.choices config.levels)
      (ExecutableNumbersWithIdentity.reducer config.levels) config.fuel s.context valid term A.erase
      ⟨_,result.2.down.1,result.2.down.2.erase⟩
    return ⟨A,term,result.1,rfl,rfl,result.2.down.2,result.2.down.1,checked.down⟩

def issue (s : Frame) (valid : CtxFormed R s.context) (item : Item) :
    Except Stop {t : Frame // Step R s item t} :=
  match item with
  | .family d => family config s valid d
  | .definition b =>
    if fresh : resolve s.names b.name = none then
      match judge config s valid ⟨b.type,b.value⟩ with
      | none => .error (.body b.name)
      | some ok => .ok ⟨s.add b.name ok.val.erase,by
          obtain ⟨w,u,rA,rw,typed,hu,value⟩ := ok.property
          exact Issued.intro fresh rA rw typed hu value⟩
    else .error (.clash b.name)

def library :
    (s : Frame) → CtxFormed R s.context → (ds : List Item) →
    Except Stop {t : Frame // Library R s ds t}
  | s,_,[] => .ok ⟨s,.nil⟩
  | s,h,d::ds => do
    let issued ← issue config s h d
    let rest ← library issued.val (Step.formed (S₀).levels issued.property h) ds
    return ⟨rest.val,.cons issued.property rest.property⟩

/-- Each client is a question, not a declaration in the context
of the next client. The signature is checked once for the block. -/
structure Review (ds : List Item) (queries : List Claim) where
  result : Frame
  admitted : Library R Frame.empty ds result
  formed : CtxFormed R result.context
  client : ∀ c ∈ queries, Supported R result c

def replay (ds : List Item) (queries : List Claim) : Except Stop (Review config ds queries) := do
  let checked ← library config Frame.empty .nil ds
  have good : CtxFormed R checked.val.context := checked.property.formed (S₀).levels .nil
  if valid : queries.all (fun c => (judge config checked.val good c).isSome) then
    return ⟨checked.val,checked.property,good,by
      intro c member
      have ok := List.all_eq_true.mp valid c member
      exact ⟨_,(Option.get _ ok).property⟩⟩
  else throw .query

def accepts (ds : List Item) (queries : List Claim) : Bool :=
  (replay config ds queries).toOption.isSome

theorem accepts_iff (ds : List Item) (queries : List Claim) :
    accepts config ds queries = true ↔
      accepts config ds [] = true ∧ ∀ c ∈ queries, accepts config ds [c] = true := by
  cases h : library config Frame.empty .nil ds with
  | error why => simp [accepts,replay,h,bind,Except.bind,Except.toOption]
  | ok checked =>
    have valid : CtxFormed R checked.val.context := checked.property.formed (S₀).levels .nil
    have walk (cs : List Claim) : accepts config ds cs = true ↔
        ∀ c ∈ cs, (judge config checked.val valid c).isSome = true := by
      simp only [accepts,replay,h,bind,Except.bind]
      split
      · rename_i all
        exact iff_of_true rfl (List.all_eq_true.mp all)
      · rename_i failed
        exact iff_of_false (by intro eq; contradiction)
          (fun yes => failed (List.all_eq_true.mpr yes))
    simp only [walk]
    simp

/-- A published success has one interpretation context for the
whole block. Every constructor and every client may be transported
through the same assignment of meanings to the slots. -/
theorem accepts_sound {ds : List Item} {queries : List Claim}
    (ok : accepts config ds queries = true) :
    ∃ s : Frame, CtxFormed R s.context ∧
      (∀ item ∈ ds, ∃ start issued, Step R start item issued ∧ Extension issued s) ∧
      ∀ c ∈ queries, Supported R s c := by
  unfold accepts at ok
  cases h : replay config ds queries with
  | error why => simp [h,Except.toOption] at ok
  | ok r => exact ⟨r.result,r.formed,fun _ member => r.admitted.atEntry member,r.client⟩

end Mettapedia.Validation.MeTTa.Relay.SignatureFormation
