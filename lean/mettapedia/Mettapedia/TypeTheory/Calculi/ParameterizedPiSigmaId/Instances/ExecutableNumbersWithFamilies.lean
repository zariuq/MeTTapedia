module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithFamilies
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.NativeSubstitution
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CaseTreeCompile
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.ExecutableWrittenComparison
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DeclarativeArticles
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Ascription
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenPrefix
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenChecking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.AppliedSpine
import all Init.Prelude

/-!
# Reading the computation rules of an installed library

The method table and the constructor table are scanned together.
The recursor must have exactly the declared number of branches.
The discriminant and every occurrence of a recursive field are read
from the application itself.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ExecutableNumbersWithFamilies

open NumbersWithIdentity (Levels J)
open NumbersWithFamilies

abbrev FieldsOf := List (Field Tower.Head)
abbrev Term := Tm Tower.Head

variable {l : Levels} (s : Library l) {n : ℕ} {a z : Term n}

def choose (k : DeclName) : List (DeclName × FieldsOf) → List (Term n) →
    Option (FieldsOf × Term n)
  | (name,fs)::cs, m::ms => if k = name then some (fs,m) else choose k cs ms
  | _, _ => none

theorem choose_sound {k : DeclName} {cs : List (DeclName × FieldsOf)} {ms : List (Term n)}
    {fs : FieldsOf} {m : Term n} (yes : choose k cs ms = some (fs,m)) :
    ∃ i : ℕ, cs[i]? = some (k,fs) ∧ ms[i]? = some m := by
  induction cs generalizing ms with
  | nil => simp [choose] at yes
  | cons row cs ih =>
    obtain ⟨key,fields⟩ := row
    cases ms with
    | nil => simp [choose] at yes
    | cons v ms =>
      rw [choose] at yes
      split at yes
      · cases yes
        subst key
        exact ⟨0,rfl,rfl⟩
      · obtain ⟨i,hi,hv⟩ := ih yes
        exact ⟨i+1,hi,hv⟩

theorem choose_present {k : DeclName} {cs : List (DeclName × FieldsOf)} {ms : List (Term n)}
    {fs : FieldsOf} {m : Term n} {i : ℕ} (nd : (cs.map Prod.fst).Nodup)
    (key : cs[i]? = some (k,fs)) (body : ms[i]? = some m) :
    choose k cs ms = some (fs,m) := by
  induction i generalizing cs ms with
  | zero =>
    cases cs with
    | nil => contradiction
    | cons row cs =>
      cases ms with
      | nil => contradiction
      | cons v ms =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at key body
        subst row v
        simp [choose]
  | succ i ih =>
    cases cs with
    | nil => contradiction
    | cons row cs =>
      cases ms with
      | nil => contradiction
      | cons v ms =>
        obtain ⟨name,fields⟩ := row
        obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
        have tail : cs[i]? = some (k,fs) := key
        have ne : k ≠ name := by
          intro eq
          subst name
          exact absent (List.mem_map.mpr ⟨_,List.mem_of_getElem? tail,rfl⟩)
        rw [choose,ite_eq_right ne]
        exact ih rest tail (ms := ms) body

def reduceBlock (b : Block) : Term n → Option (Term n)
  | .app f x =>
    match constSpine? f, constSpine? x with
    | some (r,p::ms), some (k,xs) =>
      if r = b.elim ∧ ms.length = b.ctors.length then
        match choose k b.ctors ms with
        | some (fs,m) =>
          if xs.length = fs.length then
            some (appSpine m (xs ++ (recArgs fs xs).map (recApp r (p::ms))))
          else none
        | none => none
      else none
    | _,_ => none
  | _ => none

theorem block_iff {b : Block} (h : b ∈ s.blocks) :
    reduceBlock b a = some z ↔ IotaStep b.elim b.ctors a z := by
  constructor
  · intro yes
    unfold reduceBlock at yes
    split at yes
    · rename_i f x
      split at yes
      · rename_i r p ms k xs hf hx
        split at yes
        · rename_i good
          obtain ⟨rfl,len⟩ := good
          split at yes
          · rename_i fs m chosen
            split at yes
            · rename_i size
              obtain ⟨i,row,method⟩ := choose_sound chosen
              cases yes
              refine ⟨p,ms,i,k,fs,xs,m,len,row,size,method,?_,rfl⟩
              rw [appSpine_of_constSpine? _ hf,appSpine_of_constSpine? _ hx,recApp,appSpine_concat]
            · contradiction
          · contradiction
        · contradiction
      · contradiction
    · contradiction
  · rintro ⟨p,ms,i,k,fs,xs,m,len,row,size,method,rfl,rfl⟩
    rw [recApp,appSpine_concat,reduceBlock,constSpine?_appSpine,constSpine?_appSpine]
    simp only [len,and_self,ite_true,choose_present (block_keys s h).1 row method,size]

def reducePath : Term n → Option (Term n)
  | .app (.app (.app (.app (.app (.app (.const name) _) _) _) d) _) (.refl _) =>
    if name = J then some d else none
  | _ => none

theorem path_iff : reducePath a = some z ↔ (eliminatorComputation J).step a z := by
  constructor
  · intro eq
    unfold reducePath at eq
    split at eq
    · rename_i name A x P d y w
      split at eq
      · subst name
        exact ⟨A,x,P,d,y,w,rfl,(Option.some.inj eq).symm⟩
      contradiction
    contradiction
  · rintro ⟨_,_,_,_,_,_,rfl,rfl⟩
    simp [appSpine,reducePath]

def contract (a : Term n) : Option (Term n) :=
  match reducePath a with
  | some v => some v
  | none => s.blocks.findSome? fun b => reduceBlock b a

theorem contract_sound (yes : contract s a = some z) : (rules s).computation.step a z := by
  unfold contract at yes
  split at yes
  · rename_i v path
    cases yes
    exact running s (path_mem s) (path_iff.mp path)
  · obtain ⟨b,hb,hit⟩ := List.exists_of_findSome?_eq_some yes
    exact running s (elim_mem s hb) ((block_iff s hb).mp hit)

/-- Even before type checking, the root procedure fires exactly the
installed equations and obtains precisely their declared right sides. -/
theorem contract_iff : contract s a = some z ↔ (rules s).computation.step a z := by
  refine ⟨contract_sound s,fun step => ?_⟩
  cases h : contract s a with
  | some v =>
    exact congrArg some ((shape s).deterministic (contract_sound s h) step)
  | none =>
    unfold contract at h
    split at h
    · contradiction
    rename_i blocked
    obtain ⟨p,mem,step⟩ := RootComputation.unionAll_step (cs := computations s) step
    obtain ⟨⟨name,e⟩,inside,rfl⟩ := List.mem_map.mp mem
    change e.root.step a z at step
    rcases (member_iff s).mp inside with ⟨_,rfl⟩ | ⟨b,hb,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩⟩
    · exact (Option.not_mem_none _ (blocked ▸ path_iff.mpr step)).elim
    · contradiction
    · have failed := List.findSome?_eq_none_iff.mp h b hb
      rw [(block_iff s hb).mpr step] at failed
      contradiction
    · contradiction

def root : ExecutableReduction.RootEvaluator (rules s) := fun {_} a =>
  match hit : contract s a with
  | none => none
  | some z => some ⟨z,contract_sound s hit⟩

/-- All the generated recursors inspect the last argument of a
complete spine. Partial applications remain values. -/
def plan : ExecutableWeakHead.Plan Tower.Head := fun {_} t =>
  match constSpine? t with
  | some (head,args) =>
    match roles s head with
    | .computes arity _ => if args.length = arity then [.argument .here] else []
    | _ => []
  | none => []

theorem plan_step (step : (rules s).computation.step a z) :
    plan s a = [.argument .here] := by
  obtain ⟨c,arity,tree,args,role,rfl,len,_⟩ := (shape s).spine step
  simp [plan,constSpine?_appSpine,role,len]

theorem plan_partial {b : Block} (hb : b ∈ s.blocks) {xs : List (Term n)}
    (short : xs.length < b.ctors.length+2) :
    plan s (appSpine (.const b.elim) xs) = [] := by
  simp [plan,constSpine?_appSpine,role s (elim_mem s hb),Block.method,ne_of_lt short]

def reducer : ExecutableReduction.Reducer (rules s) := fun budget {_} t => do
  let r ← ExecutableWeakHead.run (rules s) (root s) (plan s) budget t
  return ⟨r.value,r.reduction⟩

instance (h : Tower.Head) : Decidable ((setting s).R.isUniverse h) :=
  ExecutableTowerChoices.universeDecidable h

instance : DecidableRel (setting s).R.headEq := LevelTower.instDecidableHeadEq
instance : DecidableRel (setting s).R.cumulative := LevelTower.instDecidableCumulative

def choices : ExecutableChecking.HeadChoices (rules s) where
  typing h := some (ExecutableTowerChoices.typing h)
  join := ExecutableTowerChoices.join

open ExecutableWrittenChecking (SourceContext)

def check (budget : ℕ) (Γ : SourceContext Tower.Head n) (x A : ATm Tower.Head n) :=
  ExecutableWrittenChecking.acceptsSource (setting s) (facts s) (roots s) (heads s) (algebra s)
    (formed s) (choices s) (reducer s) budget Γ x A

def compare (budget : ℕ) (Γ : SourceContext Tower.Head n) (x y A : ATm Tower.Head n) :=
  (ExecutableWrittenChecking.comparison (setting s) (facts s) (roots s) (heads s) (algebra s)
    (formed s) (choices s) (reducer s) budget Γ x y A).isSome

theorem checked {Γ : SourceContext Tower.Head n} {x A : ATm Tower.Head n} {budget : ℕ}
    (yes : check s budget Γ x A = true) :
    Γ.Formed (rules s) ∧ (∃ u, (rules s).isUniverse u ∧ ATyped (rules s) Γ.erase A (.head u)) ∧
      ATyped (rules s) Γ.erase x A.erase := by
  obtain ⟨wf,dom⟩ := ExecutableWrittenChecking.acceptsSource_formation (setting s)
    (facts s) (roots s) (heads s) (algebra s) (formed s) (choices s) (reducer s) yes
  exact ⟨wf,dom,ExecutableWrittenChecking.acceptsSource_sound (setting s)
    (facts s) (roots s) (heads s) (algebra s) (formed s) (choices s) (reducer s) yes⟩

theorem compared {Γ : SourceContext Tower.Head n} {x y A : ATm Tower.Head n} {budget : ℕ}
    (yes : compare s budget Γ x y A = true) :
    ExecutableWrittenChecking.Agreement (rules s) Γ x y A := by
  obtain ⟨proof,_⟩ := Option.isSome_iff_exists.mp yes
  exact proof.down

theorem no_bottom (h : naturals l ∈ s.blocks) (i : ℕ) (p : ATm Tower.Head 0) (budget : ℕ) :
    check s budget .nil p (.pi (.head (.sort (.const i))) (.var 0)) = false :=
  Bool.eq_false_iff.mpr fun yes =>
    consistency s h (p := p.erase) (.const i) (checked s yes).2.2.erase

theorem canonical_result {b : Block} (hb : b ∈ s.blocks) (self : Recursive b)
    {t : ATm Tower.Head 0} {budget : ℕ} (yes : check s budget .nil t (.const b.name) = true) :
    ∃! z, Tree b z ∧ Equal (rules s) .nil t.erase z (.const b.name) :=
  canonical s hb self (checked s yes).2.2.erase

namespace Declaration

open NativeSyntax
open Mettapedia.TypeTheory.UniverseLevel (LevelExpr)
open TelescopeAbstraction (closeType)

abbrev Written := ATm Tower.Head
abbrev Level := LevelExpr ℕ

/-- Each constructor arrives with its entire written type. The caller
does not identify the recursive positions. -/
structure Source where
  name : DeclName
  elim : DeclName
  ctors : List (DeclName × Written 0)
  universeLevel : Level
  motive : Level

/-- An annotation in a lambda domain also has to be closed. Recover
the original closed term before taking any erasure. -/
def closed (x : Written n) := decode 0 (encode x)

theorem closed_iff {x : Written n} {y : Written 0} :
    closed x = some y ↔ x = ATm.rename Fin.elim0 y := by
  have fixed : encode (ATm.rename (m := n) Fin.elim0 y) = encode y := by
    rw [encode_rename Fin.elim0 id (fun i => Fin.elim0 i), renameRaw_id]
  constructor
  · intro yes
    exact encode_injective ((encode_decode yes).symm.trans fixed.symm)
  · rintro rfl
    rw [closed, fixed, decode_encode]

variable (budget : ℕ) (T : DeclName) (u : Level)

def direct (T : DeclName) : Written n → Bool
  | .const k => k == T
  | _ => false

def readField (A : Written n) : Option (Field Tower.Head) :=
  if direct T A then some .recursive
  else do
    let x ← closed A
    if check s budget .nil x (.head (.sort u)) then some (.closed x.erase)
    else none

def read : {m : ℕ} → Written m → Option FieldsOf
  | _, .const k => if k = T then some [] else none
  | _, .pi A rest => do return (← readField s budget T u A) :: (← read rest)
  | _, _ => none

inductive Domain : {m : ℕ} → Written m → Field Tower.Head → Prop where
  | child {m : ℕ} : Domain (m := m) (.const T) .recursive
  | stored {m : ℕ} {x : Written 0} :
      ATyped (rules s) .nil x (.head (.sort u)) →
      Domain (m := m) (ATm.rename Fin.elim0 x) (.closed x.erase)

inductive Telescope : {m : ℕ} → Written m → FieldsOf → Prop where
  | result {m : ℕ} : Telescope (m := m) (.const T) []
  | field {m : ℕ} {A : Written m} {t : Written (m+1)} {f fs} :
      Domain s T u A f → Telescope t fs → Telescope (.pi A t) (f :: fs)

variable {s budget T u}

theorem domain {A : Written n} {f : Field Tower.Head}
    (readable : readField s budget T u A = some f) : Domain s T u A f := by
  unfold readField at readable
  split at readable
  · rename_i h
    cases readable
    cases A <;> simp [direct] at h
    subst_vars
    exact .child
  · cases h : closed A with
    | none => simp [h] at readable
    | some x =>
      cases ok : check s budget .nil x (.head (.sort u)) <;> simp [h,ok] at readable
      subst f
      rw [closed_iff.mp h]
      exact .stored (checked s ok).2.2

theorem telescope {x : Written n} {fs : FieldsOf} (ok : read s budget T u x = some fs) :
    Telescope s T u x fs := by
  induction x generalizing fs with
  | const k =>
    rw [read] at ok
    split at ok
    · subst k
      cases ok
      exact .result
    contradiction
  | pi A t _ ih =>
    cases ha : readField s budget T u A <;> cases ht : read s budget T u t <;>
      simp [read,ha,ht] at ok
    subst fs
    exact .field (domain ha) (ih ht)
  | _ => simp [read] at ok

theorem Domain.erasure {A : Written n} {f : Field Tower.Head} (d : Domain s T u A f) :
    A.erase = liftClosed (f.type T) := by
  cases d with
  | child => rfl
  | stored => exact ATm.erase_rename _ _

theorem Telescope.small {x : Written n} {fs : FieldsOf}
    (row : Telescope s T u x fs) {F : Term 0} (mem : Field.closed F ∈ fs) :
    Typed (rules s) .nil F (.head (.sort u)) := by
  induction row with
  | result => contradiction
  | field d _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · cases d with
      | stored typed => exact typed.erase
    · exact ih tail

/-- Reassemble the telescope in the original order, including all
payloads before and between recursive children. -/
theorem Telescope.erasure {x : Written n} {fs : FieldsOf} (row : Telescope s T u x fs) :
    ∀ (done all : FieldsOf), done.length = n → all = done ++ fs →
      closeType (ofEntries (ctorEntry T all) n) x.erase = ctorType T all := by
  induction row with
  | result =>
    intro done all len eq
    rw [List.append_nil] at eq
    subst all
    subst_vars
    rfl
  | @field m A t f tail d _ ih =>
    intro done all len eq
    have entry : ctorEntry T all m = A.erase := by
      rw [d.erasure, eq, ← len]
      have valid : done.length < (done ++ f :: tail).length := by simp
      rw [ctorEntry_eq valid]
      simp
    rw [ATm.erase, ← entry]
    exact ih (done ++ [f]) all (by simp [len]) (by simp [eq])

/-- Extension validates the full written type in its new signature,
including typed lambda annotations inside earlier field types. -/
theorem Telescope.formed {x : Written n} {fs : FieldsOf} (row : Telescope s T u x fs)
    {t : Library l} (inc : s.blocks ⊆ t.blocks)
    (head : (rules t).constantType T = some (.head (.sort u))) (Γ : Ctx Tower.Head n) :
    ∃ i, ATyped (rules t) Γ x (.head (.sort i)) := by
  have self : ∀ {m} {Δ : Ctx Tower.Head m}, ATyped (rules t) Δ (.const T) (.head (.sort u)) :=
    fun {_ _} => .const head (.headType (.sort u)) (.sort _)
  induction row with
  | result => exact ⟨_,self⟩
  | @field m A y f rest d _ ih =>
    have arg : ATyped (rules t) Γ A (.head (.sort u)) := by
      cases d with
      | child => exact self
      | stored typed =>
        exact (ATyped.mono (extension s inc) typed).rename (ρ := Fin.elim0) (fun i => Fin.elim0 i)
    obtain ⟨j,body⟩ := ih (.snoc Γ A.erase)
    exact ⟨_,.piForm arg (.sort u) body (.sort j) (.sorts u j)⟩

abbrev Types := List (DeclName × Written 0)
abbrev Plans := List (DeclName × FieldsOf)

def readRows (s : Library l) (budget : ℕ) (T : DeclName) (u : Level) :
    Types → Option Plans
  | [] => some []
  | (k,A) :: rows => do
    let fs ← read s budget T u A
    return (k,fs) :: (← readRows s budget T u rows)

def Rows (s : Library l) (T : DeclName) (u : Level) (ts : Types) (ps : Plans) : Prop :=
  List.Forall₂ (fun x y => x.1 = y.1 ∧ Telescope s T u x.2 y.2) ts ps

theorem rows {ts : Types} {ps : Plans}
    (ok : readRows s budget T u ts = some ps) : Rows s T u ts ps := by
  induction ts generalizing ps with
  | nil =>
    cases ok
    exact .nil
  | cons row rest ih =>
    obtain ⟨k,A⟩ := row
    cases ha : read s budget T u A <;> cases ht : readRows s budget T u rest <;>
      simp [readRows,ha,ht] at ok
    subst ps
    exact .cons ⟨rfl,telescope ha⟩ (ih ht)

theorem Rows.original {ts : Types} {ps : Plans} (ok : Rows s T u ts ps) {k fs}
    (mem : (k,fs) ∈ ps) : ∃ A, (k,A) ∈ ts ∧ Telescope s T u A fs := by
  unfold Rows at ok
  induction ok with
  | nil => contradiction
  | @cons a b xs ys h _ ih =>
    rcases a with ⟨x,A⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨A, List.mem_cons.mpr (.inl (Prod.ext h.1.symm rfl)), h.2⟩
    · obtain ⟨v,m,ty⟩ := ih tail
      exact ⟨v,List.mem_cons_of_mem _ m,ty⟩

theorem Rows.compiled {ts : Types} {ps : Plans} (ok : Rows s T u ts ps) {k A}
    (mem : (k,A) ∈ ts) : ∃ fs, (k,fs) ∈ ps ∧ Telescope s T u A fs := by
  unfold Rows at ok
  induction ok with
  | nil => contradiction
  | @cons a b xs ys h _ ih =>
    rcases b with ⟨y,fs⟩
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨fs,List.mem_cons.mpr (.inl (Prod.ext h.1 rfl)),h.2⟩
    · obtain ⟨v,m,ty⟩ := ih tail
      exact ⟨v,List.mem_cons_of_mem _ m,ty⟩

def Source.block (d : Source) (ps : Plans) : Block :=
  ⟨d.name,d.elim,ps,d.universeLevel,d.motive⟩

theorem Source.small (d : Source) {ps : Plans}
    (typed : Rows s d.name d.universeLevel d.ctors ps) : Fields (rules s) (d.block ps) := by
  intro k fs F row h
  obtain ⟨_,_,tele⟩ := typed.original row
  exact tele.small h

/-- The order matters: the predicate used for each stored type is
the checker of the already installed library. Failure is inconclusive
when the checker ran out of fuel. -/
def install (s : Library l) (budget : ℕ) (d : Source) : Option (Library l) :=
  match ok : readRows s budget d.name d.universeLevel d.ctors with
  | none => none
  | some ps =>
    if fresh : ((entries s ++ (d.block ps).entries).map Prod.fst).Nodup then
      some (s.extend (d.block ps) (d.small (rows ok)) fresh)
    else none

variable {d : Source} {t : Library l}

theorem installation (h : install s budget d = some t) :
    ∃ ps, Rows s d.name d.universeLevel d.ctors ps ∧ t.blocks = s.blocks ++ [d.block ps] := by
  unfold install at h
  split at h
  · contradiction
  · rename_i ps ok
    split at h
    · cases h
      exact ⟨ps,rows ok,rfl⟩
    contradiction

theorem extends_library (h : install s budget d = some t) : s.blocks ⊆ t.blocks := by
  obtain ⟨ps,_,eq⟩ := installation h
  rw [eq]
  exact (List.sublist_append_left _ _).subset

/-- Every input row is typed, with its annotations, and the type
actually associated with its name is exactly the erasure of that row. -/
theorem constructor (h : install s budget d = some t)
    {k A} (source : (k,A) ∈ d.ctors) :
    (rules t).constantType k = some A.erase ∧ ∃ i, ATyped (rules t) .nil A (.head (.sort i)) := by
  obtain ⟨ps,rows,eq⟩ := installation h
  have present : d.block ps ∈ t.blocks := by rw [eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨fs,mem,tele⟩ := rows.compiled source
  have written : A.erase = ctorType d.name fs := tele.erasure [] fs rfl rfl
  refine ⟨?_,tele.formed (extends_library h) (declared t (head_mem t present)) .nil⟩
  rw [written]
  exact declared t (ctor_mem t present mem)

/-- Earlier computations retain both their positive and negative root
judgments. The arguments may use the new constructors. -/
theorem old_contract (h : install s budget d = some t)
    {k e} (old : (k,e) ∈ entries s) (xs : List (Term n)) :
    contract t (appSpine (.const k) xs) = contract s (appSpine (.const k) xs) := by
  have iff (y : Term n) := (contract_iff t (a := appSpine (.const k) xs) (z := y)).trans
    ((old_root s (extends_library h) old).trans (contract_iff s).symm)
  cases eq : contract s (appSpine (.const k) xs) with
  | some y => exact (iff y).mpr eq
  | none =>
    cases ext : contract t (appSpine (.const k) xs) with
    | none => rfl
    | some y => exact (Option.not_mem_none _ (eq ▸ (iff y).mp ext)).elim

/-- Read a list in order. A failure prevents every later declaration
from using a name that failed to install. -/
def load (s : Library l) (budget : ℕ) : List Source → Option (Library l)
  | [] => some s
  | d :: ds => do load (← install s budget d) budget ds

theorem included {ds : List Source} (ok : load s budget ds = some t) : s.blocks ⊆ t.blocks := by
  induction ds generalizing s with
  | nil => cases ok; exact fun _ h => h
  | cons d ds ih =>
    cases h : install s budget d with
    | none => simp [load,h] at ok
    | some v =>
      have later : load v budget ds = some t := by simpa [load,h] using ok
      exact fun _ m => ih later (extends_library h m)

/-- Every announced constructor retains the written type it had
when admitted, even in a later declaration's context. -/
theorem source_type {ds : List Source} (ok : load s budget ds = some t)
    (row : d ∈ ds) {k A} (source : (k,A) ∈ d.ctors) :
    (rules t).constantType k = some A.erase ∧ ∃ i, ATyped (rules t) .nil A (.head (.sort i)) := by
  induction ds generalizing s with
  | nil => contradiction
  | cons b ds ih =>
    cases h : install s budget b with
    | none => simp [load,h] at ok
    | some v =>
      have later : load v budget ds = some t := by simpa [load,h] using ok
      rcases List.mem_cons.mp row with rfl | m
      · obtain ⟨entry,i,typed⟩ := constructor h source
        have sub := extension v (included later)
        exact ⟨sub.constantType entry,i,ATyped.mono sub typed⟩
      · exact ih later m

theorem consistent {ds : List Source} (ok : load (Library.numbers l) budget ds = some t)
    {i : Level} {p : Term 0} :
    ¬ Typed (rules t) .nil p (.pi (.head (.sort i)) (.var 0)) :=
  consistency t (included ok (List.mem_singleton_self _)) i

/-- Declaring a type whose every constructor needs a direct child
does not create a closed inhabitant. -/
theorem circular {k k₁ : DeclName} {u v : Level}
    (ok : install s budget ⟨T,k,[(k₁,.pi (.const T) (.const T))],u,v⟩ = some t)
    {p : Term 0} : ¬ Typed (rules t) .nil p (.const T) := by
  let d : Source := ⟨T,k,[(k₁,.pi (.const T) (.const T))],u,v⟩
  have computed : readRows s budget T u d.ctors = some [(k₁,[.recursive])] := by
    simp [d,readRows,read,readField,direct]
  change install s budget d = some t at ok
  unfold install at ok
  split at ok
  · contradiction
  rename_i plans parse
  have plan : plans = [(k₁,[.recursive])] := Option.some.inj (parse.symm.trans computed)
  subst plans
  split at ok
  · cases ok
    exact no_base _ (b := d.block [(k₁,[.recursive])])
      (List.mem_append_right _ (List.mem_singleton_self _)) (by
        intro name fs mem
        obtain rfl := (Prod.mk.inj (List.mem_singleton.mp mem)).2
        exact List.mem_singleton_self _)
  contradiction

end Declaration

/-! ## Reading constructor types with dependent payloads -/

namespace Declaration

open DependentFields
open WrittenTelescope (abstractType erase_type)
open TelescopeAbstraction (closeType)

variable {T : DeclName} {u : Level} {s t : Library l} {budget : ℕ}

inductive Payload (s : Library l) (u : Level) :
    {m : ℕ} → SourceContext Tower.Head m → Prop where
  | empty : Payload s u .nil
  | extend {m : ℕ} {Γ : SourceContext Tower.Head m} {A : Written m} :
      Payload s u Γ → ATyped (rules s) Γ.erase A (.head (.sort u)) → Payload s u (.snoc Γ A)

theorem Payload.small {Γ : SourceContext Tower.Head n} (typed : Payload s u Γ) :
    Small (rules s) (.sort u) Γ.erase := by
  induction typed with
  | empty => exact .nil
  | extend _ ty ih => exact .snoc ih ty.erase

/-- Preserve the written prefix and tail separately. The public
constructor still takes the arguments one at a time. -/
structure Layout where
  width : ℕ
  inputs : SourceContext Tower.Head width
  rest : Written width
  fields : FieldsOf

def Layout.source (p : Layout) := abstractType p.inputs p.rest

def Layout.plan : Layout → FieldsOf
  | ⟨0,_,_,fs⟩ => fs
  | ⟨_+1,Γ,_,fs⟩ => .closed (code Γ.erase) :: fs

def Layout.constructor (k : DeclName) : Layout → Term 0
  | ⟨0,_,_,_⟩ => .const k
  | ⟨_+1,Γ,_,_⟩ => curry Γ.erase (.const k)

def Layout.method (g : Term n) : Layout → Term n
  | ⟨0,_,_,_⟩ => g
  | ⟨_+1,Γ,_,_⟩ => adapt Γ.erase g

def Layout.Valid (s : Library l) (T : DeclName) (u : Level) (p : Layout) : Prop :=
  Payload s u p.inputs ∧ Telescope s T u p.rest p.fields

def finish (s : Library l) (budget : ℕ) (T : DeclName) (u : Level)
    (Γ : SourceContext Tower.Head n) (x : Written n) : Option Layout := do
  return ⟨n,Γ,x,← read s budget T u x⟩

def collect (s : Library l) (budget : ℕ) (T : DeclName) (u : Level) :
    {m : ℕ} → SourceContext Tower.Head m → Written m → Option Layout
  | _, Γ, .pi A rest =>
    if direct T A then finish s budget T u Γ (.pi A rest)
    else if check s budget Γ A (.head (.sort u)) then collect s budget T u (.snoc Γ A) rest
    else none
  | _, Γ, x => finish s budget T u Γ x

/-- Prefer the original field representation when the row is already
independent. No order or multiplicity of recursive arguments changes. -/
def layout (s : Library l) (budget : ℕ) (T : DeclName) (u : Level) (x : Written 0) : Option Layout :=
  match finish s budget T u .nil x with
  | some p => some p
  | none => collect s budget T u .nil x

variable {Γ : SourceContext Tower.Head n} {p : Layout} {x : Written n}

theorem finished (start : Payload s u Γ) (ok : finish s budget T u Γ x = some p) :
    p.Valid s T u ∧ p.source = abstractType Γ x := by
  unfold finish at ok
  obtain ⟨fs,parsed,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨⟨start,telescope parsed⟩,rfl⟩

theorem collected (start : Payload s u Γ) (ok : collect s budget T u Γ x = some p) :
    p.Valid s T u ∧ p.source = abstractType Γ x := by
  induction x with
  | pi A rest _ ih =>
    rw [collect] at ok
    split at ok
    · exact finished start ok
    split at ok
    · rename_i checkedA
      exact ih (.extend start (checked s checkedA).2.2) ok
    contradiction
  | _ => exact finished start ok

theorem layout_sound {A : Written 0} (ok : layout s budget T u A = some p) :
    p.Valid s T u ∧ p.source = A := by
  unfold layout at ok
  split at ok
  · rename_i read
    cases ok
    exact finished .empty read
  · exact collected .empty ok

theorem Layout.Valid.small (ok : p.Valid s T u) {F : Term 0}
    (stored : Field.closed F ∈ p.plan) : Typed (rules s) .nil F (.head (.sort u)) := by
  rcases p with ⟨_ | n,Γ,B,fs⟩
  · exact ok.2.small stored
  · rcases List.mem_cons.mp stored with h | h
    · cases h
      exact code_typed (Prefix.level s u) ok.1.small
    · exact ok.2.small h

theorem Telescope.tail_type {fs : FieldsOf} (row : Telescope s T u x fs) :
    x.erase = liftClosed (ctorType T fs) := by
  rw [← suffix_type]
  induction row with
  | result => rfl
  | field arg _ ih => rw [ATm.erase,arg.erasure,ih,suffix]

theorem Layout.Valid.written (ok : p.Valid s T u) (inc : s.blocks ⊆ t.blocks)
    (head : (rules t).constantType T = some (.head (.sort u))) :
    ∃ i, ATyped (rules t) .nil p.source (.head (.sort i)) := by
  rcases p with ⟨n,Γ,tail,fs⟩
  obtain ⟨i,typed⟩ := ok.2.formed inc head Γ.erase
  change ATyped (rules t) Γ.erase tail (.head (.sort i)) at typed
  have data : Payload s u Γ := ok.1
  change ∃ j, ATyped (rules t) .nil (abstractType Γ tail) (.head (.sort j))
  clear ok
  induction data generalizing i with
  | empty => exact ⟨i,typed⟩
  | @extend _ _ A _ ty ih =>
    exact ih (.pi A tail) (.max u i)
      (.piForm (ATyped.mono (extension s inc) ty) (.sort u) typed (.sort i) (.sorts u i))

theorem Layout.Valid.typed (ok : p.Valid s T u) (inc : s.blocks ⊆ t.blocks)
    {k : DeclName} (ctor : (rules t).constantType k = some (ctorType T p.plan)) :
    Typed (rules t) .nil (p.constructor k) p.source.erase := by
  obtain ⟨v,hv,form⟩ := formed t ctor
  have fn : Typed (rules t) .nil (.const k) (liftClosed (ctorType T p.plan)) := .const ctor form hv
  rcases p with ⟨_ | n,Γ,B,fs⟩
  · cases Γ
    change Typed _ _ _ B.erase
    rw [ok.2.tail_type]
    exact fn
  · have type : IsType (rules t) .nil (liftClosed (ctorType T (.closed (code Γ.erase) :: fs))) :=
      ⟨_,hv,Typed.liftClosed form⟩
    change Typed _ _ _ (liftClosed (ctorType T (.closed (code Γ.erase) :: fs))) at fn
    rw [ctor_cons] at type fn
    have small : Small (rules t) (.sort u) Γ.erase :=
      Small.mono (extension s inc) ok.1.small
    have value := (curry_typed (setting t).levels (Prefix.level t u) small type fn).2
    rw [curried_closed] at value
    change Typed _ _ _ (abstractType Γ B).erase
    rw [erase_type,ok.2.tail_type]
    exact value

abbrev Layouts := List (DeclName × Layout)

def compiled (ps : Layouts) : Plans :=
  ps.map fun row => (row.1,row.2.plan)

def originals (ps : Layouts) : Types :=
  ps.map fun row => (row.1,row.2.source)

def readLayouts (s : Library l) (budget : ℕ) (T : DeclName) (u : Level) :
    Types → Option Layouts
  | [] => some []
  | (k,A) :: ts => do
    let p ← layout s budget T u A
    return (k,p) :: (← readLayouts s budget T u ts)

theorem readLayouts_sound {ts : Types} {ps : Layouts}
    (ok : readLayouts s budget T u ts = some ps) :
    originals ps = ts ∧ ∀ row ∈ ps, row.2.Valid s T u := by
  induction ts generalizing ps with
  | nil => cases ok; exact ⟨rfl,by simp⟩
  | cons row rest ih =>
    obtain ⟨k,A⟩ := row
    rw [readLayouts] at ok
    obtain ⟨head,hp,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail,ht,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    obtain ⟨good,written⟩ := layout_sound hp
    obtain ⟨rows,valid⟩ := ih ht
    refine ⟨?_,?_⟩
    · change (k,head.source) :: originals tail = _
      rw [written,rows]
    · intro q h
      rcases List.mem_cons.mp h with rfl | m
      · exact good
      exact valid q m

theorem member {ps : Layouts} {k : DeclName} (inRows : (k,p) ∈ ps) :
    (k,p.plan) ∈ compiled ps :=
  List.mem_map.mpr ⟨_,inRows,rfl⟩

theorem small_layouts {d : Source} {ps : Layouts}
    (ok : readLayouts s budget d.name d.universeLevel d.ctors = some ps) :
    Fields (rules s) (d.block (compiled ps)) := by
  intro k fs F row mem
  obtain ⟨r,inRows,eq⟩ := List.mem_map.mp (show (k,fs) ∈ compiled ps from row)
  have same : r.2.plan = fs := (Prod.mk.inj eq).2
  subst fs
  exact ((readLayouts_sound ok).2 r inRows).small mem

/-- Only the result of reading complete rows can supply the payloads
to the ordered installation. A collision stops the entire block. -/
def elaborate (s : Library l) (budget : ℕ) (d : Source) : Option (Layouts × Library l) :=
  match ok : readLayouts s budget d.name d.universeLevel d.ctors with
  | none => none
  | some ps =>
    let b := d.block (compiled ps)
    if fresh : ((entries s ++ b.entries).map Prod.fst).Nodup then
      some (ps,s.extend b (small_layouts (d := d) ok) fresh)
    else none

variable {d : Source} {ps : Layouts} {k : DeclName}

theorem elaborated (ok : elaborate s budget d = some (ps,t)) :
    originals ps = d.ctors ∧ (∀ r ∈ ps, r.2.Valid s d.name d.universeLevel) ∧
    t.blocks = s.blocks ++ [d.block (compiled ps)] := by
  unfold elaborate at ok
  split at ok
  · contradiction
  · rename_i plans read
    dsimp only at ok
    split at ok
    · cases ok
      exact ⟨(readLayouts_sound read).1,(readLayouts_sound read).2,rfl⟩
    contradiction

theorem elaboration_includes (ok : elaborate s budget d = some (ps,t)) :
    s.blocks ⊆ t.blocks := by
  rw [(elaborated ok).2.2]
  exact (List.sublist_append_left _ _).subset

theorem added (ok : elaborate s budget d = some (ps,t)) :
    d.block (compiled ps) ∈ t.blocks := by
  rw [(elaborated ok).2.2]
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The constructor takes the actual written fields. Both the formation
of that type with its annotations and the typing of its inhabitant
survive all later extensions. -/
theorem exported {later : Library l} {A : Written 0}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks)
    (source : (k,A) ∈ d.ctors) :
    ∃ p, (k,p) ∈ ps ∧ p.source = A ∧
      (∃ i, ATyped (rules later) .nil A (.head (.sort i))) ∧
      Typed (rules later) .nil (p.constructor k) A.erase := by
  obtain ⟨rows,valid,_⟩ := elaborated ok
  rw [← rows] at source
  obtain ⟨⟨name,plan⟩,present,eq⟩ := List.mem_map.mp source
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have data := valid _ present
  have older : s.blocks ⊆ later.blocks := fun _ h => inc (elaboration_includes ok h)
  have now := inc (added ok)
  refine ⟨plan,present,rfl,data.written older (declared later (head_mem later now)),?_⟩
  exact data.typed older (declared later (ctor_mem later now (member present)))

/-- New blocks preserve the empty-type exclusion. -/
theorem no_bottom (ok : elaborate s budget d = some (ps,t))
    (nat : naturals l ∈ s.blocks) (i : Level) {proof : Term 0} :
    ¬ Typed (rules t) .nil proof (.pi (.head (.sort i)) (.var 0)) :=
  consistency t (elaboration_includes ok nat) i

/-- The selected constructor remains available at its original arity,
even after importing other blocks. -/
theorem implementation {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks)
    (row : (k,p) ∈ ps) :
    Typed (rules later) .nil (p.constructor k) p.source.erase := by
  have data := (elaborated ok).2.1 _ row
  have older : s.blocks ⊆ later.blocks := fun _ h => inc (elaboration_includes ok h)
  exact data.typed older (declared later (ctor_mem later (inc (added ok)) (member row)))

def Layout.methodType (p : Layout) (T c : DeclName) (P : Term n) : Term n :=
  match p with
  | ⟨0,_,_,fs⟩ => caseType T c fs P
  | ⟨_+1,Γ,_,fs⟩ => branchType T c Γ.erase fs P

/-- A direct method and a method over a dependent prefix both satisfy
the same induction interface. The input type follows the source
telescope, whereas the eliminator works on its semantic payload. -/
theorem receives {Δ : Ctx Tower.Head n} {g P : Term n} {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks)
    (row : (k,p) ∈ ps)
    (motive : Typed (rules later) Δ P (.pi (.const d.name) (.head (.sort d.motive))))
    (body : Typed (rules later) Δ g (p.methodType d.name k P)) :
    Typed (rules later) Δ (p.method g) (caseType d.name k p.plan P) := by
  rcases p with ⟨_ | n,Γ,B,fs⟩
  · exact body
  · have older : s.blocks ⊆ later.blocks := fun _ h => inc (elaboration_includes ok h)
    have small : Small (rules later) (.sort d.universeLevel) Γ.erase :=
      Small.mono (extension s older) ((elaborated ok).2.1 _ row).1.small
    exact Prefix.adapt_method later (inc (added ok)) (fs := fs) (k := k)
      (member row) small motive body

/-- Give the constructor its written telescope before applying it.
This checks a dependent argument at its declared domain even when
that domain cannot be synthesized from a closed sample. -/
def Layout.ascribed (k : DeclName) (p : Layout) : Written 0 :=
  ATm.ascribe p.source (.ofTm (p.constructor k))

theorem Layout.Valid.ascribed_equal (ok : p.Valid s T u) (inc : s.blocks ⊆ t.blocks)
    (head : (rules t).constantType T = some (.head (.sort u)))
    (ctor : (rules t).constantType k = some (ctorType T p.plan)) :
    AEqual (rules t) .nil (p.ascribed k) (.ofTm (p.constructor k)) p.source.erase := by
  obtain ⟨i,ty⟩ := ok.written inc head
  exact ATm.ascribe_equal (setting t) (.sort i) ty (ATyped.ofTyped (ok.typed inc ctor))

theorem Layout.Valid.ascribed (ok : p.Valid s T u) (inc : s.blocks ⊆ t.blocks)
    (head : (rules t).constantType T = some (.head (.sort u)))
    (ctor : (rules t).constantType k = some (ctorType T p.plan)) :
    ATyped (rules t) .nil (p.ascribed k) p.source.erase :=
  (ok.ascribed_equal inc head ctor).1

/-- A constructor read as a function at its public type can take
trailing arguments under binders. Comparison is at the original type,
including any dependencies between its fields. -/
theorem functional {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks)
    (row : (k,p) ∈ ps) (missing : ℕ) :
    AEqual (rules later) .nil (p.ascribed k)
      (WrittenPrefix.expand (WrittenPrefix.slots missing p.source.erase) (p.ascribed k))
      p.source.erase := by
  have valid := (elaborated ok).2.1 _ row
  have older : s.blocks ⊆ later.blocks := fun _ h => inc (elaboration_includes ok h)
  have head := declared later (head_mem later (inc (added ok)))
  obtain ⟨i,ty⟩ := valid.written older head
  exact WrittenPrefix.expand_equal missing ⟨_,.sort i,ty.erase⟩
    (valid.ascribed older head (declared later (ctor_mem later (inc (added ok)) (member row))))

def Layout.writeMethod (g : Written n) : Layout → Written n
  | ⟨0,_,_,_⟩ => g
  | ⟨w+1,Γ,_,_⟩ => .lamBare (WrittenTelescope.applyArgs Γ
      (fun i => .ofTm (project w (.var 0) i)) (ATm.rename wk g))

theorem apply_erase {m : ℕ} (Γ : SourceContext Tower.Head m) (σ : Sub Tower.Head m n)
    (f : Written n) :
    (WrittenTelescope.applyArgs Γ (fun i => .ofTm (σ i)) f).erase =
      TelescopeAbstraction.applyClosed Γ.erase σ f.erase := by
  induction Γ with
  | nil => rfl
  | snoc _ _ ih =>
    rw [WrittenTelescope.applyArgs,ATm.erase,ATm.erase_ofTm]
    exact congrArg (fun t => Tm.app t (σ 0)) (ih (tailSub σ))

theorem Layout.writeMethod_erase (p : Layout) (g : Written n) :
    (p.writeMethod g).erase = p.method g.erase := by
  rcases p with ⟨_ | n,Γ,B,fs⟩
  · rfl
  · rw [writeMethod,ATm.erase,apply_erase,ATm.erase_rename]
    rfl

/-! ## The induction principle at the written arities -/

theorem Layout.methodType_subst {m : ℕ} (p : Layout) (T c : DeclName)
    (P : Term n) (σ : Sub Tower.Head n m) :
    subst σ (p.methodType T c P) = p.methodType T c (subst σ P) := by
  rcases p with ⟨_ | n,Γ,B,fs⟩
  · exact subst_caseType T c fs σ P
  · rw [methodType,branchType,subst_curried,methodType,branchType]
    have same := subst_caseType T c (.closed (code Γ.erase) :: fs) σ P
    exact congrArg (curried Γ.erase) (Tm.pi.inj same).2

theorem method_formed {Δ : Ctx Tower.Head n} {P : Term n} {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks)
    (row : (k,p) ∈ ps)
    (motive : Typed (rules later) Δ P (.pi (.const d.name) (.head (.sort d.motive)))) :
    IsType (rules later) Δ (p.methodType d.name k P) := by
  have ty := Prefix.method_type later (inc (added ok)) (k := k) (fs := p.plan) (member row) motive
  rcases p with ⟨_ | n,Γ,B,fs⟩
  · exact ty
  · have older : s.blocks ⊆ later.blocks := fun _ h => inc (elaboration_includes ok h)
    have small : Small (rules later) (.sort d.universeLevel) Γ.erase :=
      Small.mono (extension s older) ((elaborated ok).2.1 _ row).1.small
    exact curried_formed (setting later).levels (Prefix.level later _) small
      (B := branchBody d.name k fs P) ty

def methodsType (T : DeclName) : Layouts → {n : ℕ} → Term n → Term n
  | [], _, P => .pi (.const T) (.app (rename wk P) (.var 0))
  | (key,row)::rs, _, P => .pi (row.methodType T key P) (methodsType T rs (rename wk P))

/-- The methods bound so far are kept in declaration order. Introduce
one binder per remaining method and finally return the function of
the major argument, still under the motive. -/
def methodsBody (elim : DeclName) : Layouts → {n : ℕ} → Term n → List (Term n) → Term n
  | [], _, P, ms => appSpine (.const elim) (P :: ms)
  | (_,row)::rs, _, P, ms => .lam (methodsBody elim rs (rename wk P)
      (ms.map (rename wk) ++ [row.method (.var 0)]))

def Source.principle (d : Source) (rs : Layouts) : Term 0 :=
  .pi (motiveTy d.name (.sort d.motive)) (methodsType d.name rs (.var 0))

def Source.eliminator (d : Source) (rs : Layouts) : Term 0 :=
  .lam (methodsBody d.elim rs (.var 0) [])

private theorem abstract_one {lib : Library l} {Δ : Ctx Tower.Head n}
    {A : Term n} {B x : Term (n+1)} (a : IsType (rules lib) Δ A)
    (next : IsType (rules lib) (.snoc Δ A) B ∧ Typed (rules lib) (.snoc Δ A) x B) :
    IsType (rules lib) Δ (.pi A B) ∧ Typed (rules lib) Δ (.lam x) (.pi A B) := by
  obtain ⟨u,hu,dom⟩ := a
  obtain ⟨⟨v,hv,cod⟩,body⟩ := next
  obtain ⟨w,join⟩ := (setting lib).levels.join_exists hu hv
  have hw := ((setting lib).levels.join_level join).1
  have arrow := Derivable.piForm dom hu cod hv join
  exact ⟨⟨w,hw,arrow⟩,.lamIntro arrow hw body⟩

private theorem next_methods {lib : Library l} {Δ : Ctx Tower.Head n} {P A : Term n}
    {ds : Plans} {ms : List (Term n)} {key : DeclName} {fs : FieldsOf} {body : Term (n+1)}
    (earlier : List.Forall₂ (fun r g => Typed (rules lib) Δ g (caseType T r.1 r.2 P)) ds ms)
    (added : Typed (rules lib) (.snoc Δ A) body (caseType T key fs (rename wk P))) :
    List.Forall₂ (fun r g => Typed (rules lib) (.snoc Δ A) g (caseType T r.1 r.2 (rename wk P)))
      (ds ++ [(key,fs)]) (ms.map (rename wk) ++ [body]) := by
  induction earlier with
  | nil => exact .cons added .nil
  | cons h _ ih =>
    refine .cons ?_ ih
    simpa only [← subst_projection,subst_caseType] using (Typed.weaken (extension := A) h)

private theorem methods_ok {Δ : Ctx Tower.Head n} {P : Term n} {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks)
    (rest : Layouts) (present : rest ⊆ ps) (done : Plans) (split : compiled ps = done ++ compiled rest)
    (motive : Typed (rules later) Δ P (.pi (.const d.name) (.head (.sort d.motive))))
    (ms : List (Term n))
    (ready : List.Forall₂ (fun r g => Typed (rules later) Δ g (caseType d.name r.1 r.2 P)) done ms) :
    IsType (rules later) Δ (methodsType d.name rest P) ∧
    Typed (rules later) Δ (methodsBody d.elim rest P ms) (methodsType d.name rest P) := by
  induction rest generalizing n done with
  | nil =>
    have head : Typed (rules later) Δ (.const d.name) (.head (.sort d.universeLevel)) :=
      .const (declared later (head_mem later (inc (added ok)))) (.headType (.sort d.universeLevel)) (.sort _)
    have elevated : Typed (rules later) (.snoc Δ (.const d.name)) (rename wk P)
        (.pi (.const d.name) (.head (.sort d.motive))) := motive.weaken
    have result : Typed (rules later) (.snoc Δ (.const d.name))
        (.app (rename wk P) (.var 0)) (.head (.sort d.motive)) := .appElim elevated (.var 0)
    have ty := Derivable.piForm head (.sort _) result (.sort _) (.sorts _ _)
    simp only [compiled,List.map_nil,List.append_nil] at split
    subst done
    exact ⟨⟨_,.sort _,ty⟩,Prefix.applied_recursor later (inc (added ok)) motive ready⟩
  | cons row rest ih =>
    obtain ⟨key,plan⟩ := row
    have here := present (List.mem_cons_self ..)
    have dom := method_formed ok inc here motive
    let D := plan.methodType d.name key P
    have elevated : Typed (rules later) (.snoc Δ D) (rename wk P)
        (.pi (.const d.name) (.head (.sort d.motive))) := motive.weaken
    have bound : Typed (rules later) (.snoc Δ D) (.var 0)
        (plan.methodType d.name key (rename wk P)) := by
      rw [← subst_projection,← Layout.methodType_subst,subst_projection]
      exact .var 0
    apply abstract_one dom
    apply ih (fun _ m => present (List.mem_cons_of_mem _ m)) (done ++ [(key,plan.plan)])
      _ elevated _ (next_methods ready (receives ok inc here elevated bound))
    rw [split,List.append_assoc,List.singleton_append]
    rfl

/-- All constructors, including a mixture of curried and direct
ones, share one public induction principle. It binds the motive,
each method and the subject in that order. -/
theorem principle_typed {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks) :
    IsType (rules later) .nil (d.principle ps) ∧
    Typed (rules later) .nil (d.eliminator ps) (d.principle ps) := by
  have head : Typed (rules later) .nil (.const d.name) (.head (.sort d.universeLevel)) :=
    .const (declared later (head_mem later (inc (added ok)))) (.headType (.sort d.universeLevel)) (.sort _)
  have motive : IsType (rules later) .nil (motiveTy d.name (.sort d.motive)) :=
    ⟨_,.sort _,.piForm head (.sort _) (.headType (.sort d.motive)) (.sort _) (.sorts _ _)⟩
  apply abstract_one motive
  exact methods_ok ok inc ps (fun _ h => h) [] rfl (.var 0) [] .nil

def Source.induction (d : Source) (ps : Layouts) : Written 0 :=
  .ascribe (.ofTm (d.principle ps)) (.ofTm (d.eliminator ps))

theorem induction_equal {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks) :
    AEqual (rules later) .nil (d.induction ps) (.ofTm (d.eliminator ps)) (d.principle ps) := by
  obtain ⟨⟨_,level,formed⟩,body⟩ := principle_typed ok inc
  have written := ATyped.ofTyped body
  rw [← ATm.erase_ofTm (d.principle ps)] at written
  have yes := ATm.ascribe_equal (setting later) level (ATyped.ofTyped formed) written
  rwa [ATm.erase_ofTm] at yes

theorem induction_typed {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks) :
    ATyped (rules later) .nil (d.induction ps) (d.principle ps) :=
  (induction_equal ok inc).1

theorem Layout.method_subst {m : ℕ} (p : Layout) (g : Term n) (σ : Sub Tower.Head n m) :
    subst σ (p.method g) = p.method (subst σ g) := by
  rcases p with ⟨_ | n,Γ,B,fs⟩
  · rfl
  · change subst σ (adapt Γ.erase g) = adapt Γ.erase (subst σ g)
    rw [adapt,subst,adaptBody,TelescopeAbstraction.applyClosed_subst,project_subst,subst_liftSub_wk]
    rfl

theorem methodsType_subst {m : ℕ} (T : DeclName) (rs : Layouts) (P : Term n)
    (σ : Sub Tower.Head n m) :
    subst σ (methodsType T rs P) = methodsType T rs (subst σ P) := by
  induction rs generalizing n m with
  | nil => simp only [methodsType,subst,subst_liftSub_wk,liftSub_zero]
  | cons row _ ih =>
    obtain ⟨key,p⟩ := row
    rw [methodsType,subst,Layout.methodType_subst,ih,subst_liftSub_wk,methodsType]

theorem methodsBody_subst {m : ℕ} (elim : DeclName) (rs : Layouts) (P : Term n)
    (ms : List (Term n)) (σ : Sub Tower.Head n m) :
    subst σ (methodsBody elim rs P ms) =
      methodsBody elim rs (subst σ P) (ms.map (subst σ)) := by
  induction rs generalizing n m with
  | nil => simp only [methodsBody,subst_appSpine,subst,List.map_cons]
  | cons row _ ih =>
    obtain ⟨key,p⟩ := row
    simp only [methodsBody,subst,ih,subst_liftSub_wk,List.map_append,List.map_map,Function.comp_def,
      List.map_cons,List.map_nil,Layout.method_subst,liftSub_zero]

def adaptAll : Layouts → List (Term n) → List (Term n)
  | [], _ => []
  | _::_, [] => []
  | (_,p)::rs, g::gs => p.method g :: adaptAll rs gs

private theorem snoc_method {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    {x : α} {y : β} (earlier : List.Forall₂ R xs ys) (last : R x y) :
    List.Forall₂ R (xs ++ [x]) (ys ++ [y]) := by
  induction earlier with
  | nil => exact .cons last .nil
  | cons h _ ih => exact .cons h ih

/-- A partially supplied method table may be completed in any local
context. Each argument goes to its own branch exactly once and the
motive remains fixed. -/
private theorem apply_methods {Δ : Ctx Tower.Head n} {P : Term n} {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks)
    (rest : Layouts) (present : rest ⊆ ps) (done : Plans) (split : compiled ps = done ++ compiled rest)
    (motive : Typed (rules later) Δ P (.pi (.const d.name) (.head (.sort d.motive))))
    (ms : List (Term n))
    (ready : List.Forall₂ (fun r g => Typed (rules later) Δ g (caseType d.name r.1 r.2 P)) done ms)
    (f : Term n)
    (fn : Equal (rules later) Δ f (methodsBody d.elim rest P ms) (methodsType d.name rest P))
    {gs : List (Term n)}
    (args : List.Forall₂ (fun r g => Typed (rules later) Δ g (r.2.methodType d.name r.1 P)) rest gs) :
    Equal (rules later) Δ (appSpine f gs)
      (appSpine (.const d.elim) (P :: (ms ++ adaptAll rest gs)))
      (.pi (.const d.name) (.app (rename wk P) (.var 0))) := by
  induction args generalizing done ms f with
  | nil => rwa [adaptAll,List.append_nil]
  | @cons row g rest gs received more ih =>
    obtain ⟨key,plan⟩ := row
    have here := present (List.mem_cons_self ..)
    have tail : rest ⊆ ps := fun _ h => present (List.mem_cons_of_mem _ h)
    have split' : compiled ps = (done ++ [(key,plan.plan)]) ++ compiled rest := by
      rw [split,List.append_assoc,List.singleton_append]
      rfl
    let D := plan.methodType d.name key P
    have elevated : Typed (rules later) (.snoc Δ D) (rename wk P)
        (.pi (.const d.name) (.head (.sort d.motive))) := motive.weaken
    have bound : Typed (rules later) (.snoc Δ D) (.var 0)
        (plan.methodType d.name key (rename wk P)) := by
      rw [← subst_projection,← Layout.methodType_subst,subst_projection]
      exact .var 0
    have nested := methods_ok ok inc rest tail _ split' elevated _
      (next_methods ready (receives ok inc here elevated bound))
    obtain ⟨_,hu,ty⟩ := (abstract_one (method_formed ok inc here motive) nested).1
    have beta := Derivable.betaPi ty hu nested.2 received
    have step := Derivable.appCong fn (.refl received)
    have fresh (x : Term n) : subst (subst0 g) (rename wk x) = x := inst0_rename_wk g x
    simp only [inst0,methodsBody_subst,methodsType_subst,fresh,List.map_append,
      List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.map_id',Layout.method_subst] at beta step
    have restReady : List.Forall₂ (fun r g =>
        Typed (rules later) Δ g (caseType d.name r.1 r.2 P))
        (done ++ [(key,plan.plan)]) (ms ++ [plan.method g]) := by
      exact snoc_method ready (receives ok inc here motive received)
    have result := ih tail _ split' _ restReady _ (.trans step beta)
    rw [List.append_assoc,List.singleton_append] at result
    exact result

/-- At the public name of the eliminator, supplying the original
methods computes the recursor at the adapted methods. This equality
holds under arbitrary surrounding binders and before a subject is
known. -/
theorem apply_principle {Δ : Ctx Tower.Head n} {P : Term n} {later : Library l}
    (ok : elaborate s budget d = some (ps,t)) (inc : t.blocks ⊆ later.blocks)
    (motive : Typed (rules later) Δ P (.pi (.const d.name) (.head (.sort d.motive))))
    {gs : List (Term n)}
    (args : List.Forall₂ (fun r g => Typed (rules later) Δ g (r.2.methodType d.name r.1 P)) ps gs) :
    Equal (rules later) Δ (appSpine (liftClosed (d.induction ps).erase) (P :: gs))
      (appSpine (.const d.elim) (P :: adaptAll ps gs))
      (.pi (.const d.name) (.app (rename wk P) (.var 0))) := by
  let A : Term n := .pi (.const d.name) (.head (.sort d.motive))
  have start := methods_ok ok inc ps (fun _ h => h) [] rfl
    (Δ := .snoc Δ A) (P := .var 0) (.var 0) [] .nil
  obtain ⟨⟨_,hu,ty⟩,_⟩ := principle_typed ok inc
  have lifted : Typed (rules later) Δ (liftClosed (d.principle ps)) (.head _) :=
    Typed.liftClosed ty
  rw [← subst_closed (Fin.elim0 : Sub Tower.Head 0 n), Source.principle,subst,methodsType_subst] at lifted
  have beta := Derivable.betaPi lifted hu start.2 motive
  have named := (induction_equal ok inc).2.2.substitute
    (Δ := Δ) (σ := Fin.elim0) (fun i => Fin.elim0 i)
  rw [ATm.erase_ofTm,Source.principle,Source.eliminator,subst,subst,methodsBody_subst,
    methodsType_subst,subst_closed _ (d.induction ps).erase] at named
  have init := Derivable.trans (Derivable.appCong named (.refl motive)) beta
  rw [inst0,methodsBody_subst,inst0,methodsType_subst] at init
  exact apply_methods ok inc ps (fun _ h => h) [] rfl motive [] .nil _ init args

end Declaration

/-! ## Exact checking of supplied derivations -/

namespace Articles

open DeclarativeArticles (Holds Question graph_iff checkGraph graph_mono graph_revision graphDemands)
open ExecutableWrittenChecking (Agreement)

abbrev Claim := Question Tower.Head
abbrev Row := DeclarativeArticles.Node Tower.Head ℕ

/-- All tests of a rule instance are computable. A primitive reduction
is tested by a single contraction even when its arguments are open. -/
instance decisions : DecidablePred (Holds (rules s)) := by
  intro t
  cases t with
  | headTyping h u => exact inferInstanceAs (Decidable (Tower.HeadTyping h u))
  | isUniverse u => exact ExecutableTowerChoices.universeDecidable u
  | headEq h k => exact LevelTower.instDecidableHeadEq h k
  | join u v w => exact inferInstanceAs (Decidable (Tower.Join u v w))
  | cumulative u v => exact LevelTower.instDecidableCumulative u v
  | lookup k A => exact inferInstanceAs (Decidable ((rules s).constantType k = some A))
  | root x y => exact decidable_of_iff (contract s x = some y) (contract_iff s)

def verify (q : Claim) (ds : List Row) (i : ℕ) : Bool := checkGraph (rules s) q ds i

/-- Completeness concerns the existence of an article. A particular
search with a particular fuel allowance need not find one. -/
theorem has_iff (Γ : SourceContext Tower.Head n) (x A : ATm Tower.Head n) :
    (Γ.Formed (rules s) ∧ (∃ u, (rules s).isUniverse u ∧ ATyped (rules s) Γ.erase A (.head u)) ∧
      ATyped (rules s) Γ.erase x A.erase) ↔
      ∃ ds i, verify s (.has Γ x A) ds i = true :=
  graph_iff (rules s) (0 : ℕ) (.has Γ x A)

theorem equal_iff (Γ : SourceContext Tower.Head n) (x y A : ATm Tower.Head n) :
    Agreement (rules s) Γ x y A ↔ ∃ ds i, verify s (.equal Γ x y A) ds i = true :=
  graph_iff (rules s) (0 : ℕ) (.equal Γ x y A)

theorem from_check {Γ : SourceContext Tower.Head n} {x A : ATm Tower.Head n} {budget : ℕ}
    (ok : check s budget Γ x A = true) : ∃ ds i, verify s (.has Γ x A) ds i = true :=
  (has_iff s _ _ _).mp (checked s ok)

theorem from_compare {Γ : SourceContext Tower.Head n} {x y A : ATm Tower.Head n} {budget : ℕ}
    (ok : compare s budget Γ x y A = true) : ∃ ds i, verify s (.equal Γ x y A) ds i = true :=
  (equal_iff s _ _ _ _).mp (compared s ok)

theorem no_bottom (h : naturals l ∈ s.blocks) (j : ℕ) (p : ATm Tower.Head 0)
    (ds : List Row) (i : ℕ) :
    verify s (.has .nil p (.pi (.head (.sort (.const j))) (.var 0))) ds i = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have ty := (has_iff s .nil p (.pi (.head (.sort (.const j))) (.var 0))).mpr ⟨ds,i,ok⟩
  exact consistency s h (p := p.erase) (.const j) ty.2.2.erase

variable {s : Library l} {q : Claim} {ds : List Row} {i : ℕ}

/-- The receiving library can even have different choices of levels. -/
theorem revision {k : Levels} (t : Library k) (ok : verify s q ds i = true) :
    verify t q ds i = true ↔ ∀ test ∈ graphDemands ds, Holds (rules t) test :=
  graph_revision (R := rules s) (S := rules t) ok

theorem after_load {t : Library l} {budget : ℕ} {input : List Declaration.Source}
    (read : Declaration.load s budget input = some t) (ok : verify s q ds i = true) :
    verify t q ds i = true :=
  graph_mono (extension s (Declaration.included read)) ok

/-- Only the least closed portion of the original proof is sent.
Changing the levels can change individual tests. -/
def send {l k : Levels} (s : Library l) (t : Library k)
    (q : Claim) (ds : List Row) (i : ℕ) : Bool :=
  DeclarativeArticles.migrate (rules s) (rules t) q ds i

theorem send_iff {k : Levels} (t : Library k) :
    send s t q ds i = true ↔ verify s q ds i = true ∧
      ∀ test ∈ DeclarativeArticles.support ds i, Holds (rules t) test :=
  DeclarativeArticles.migrate_iff

/-- Acceptance at the receiver gives the actual judgment there, even
if the sender has declarations the receiver has never seen. -/
theorem received {k : Levels} {t : Library k} (ok : send s t q ds i = true) :
    DeclarativeArticles.Meaning (rules t) q := by
  unfold send DeclarativeArticles.migrate at ok
  split at ok
  · contradiction
  exact (DeclarativeArticles.graph_iff (rules t) (0 : ℕ) q).mpr ⟨_,_,ok⟩

end Articles

/-! ## Bidirectional judgments at an installed signature -/

namespace Reading

open WrittenChecking
open ExecutableNumbersWithFamilies.Declaration (Written)
open Mettapedia.TypeTheory.UniverseLevel (LevelExpr)

variable {Γ : SourceContext Tower.Head n} {x y A : Written n} {u : Tower.Head}
    {budget : ℕ}

theorem levels (type : directed A .synth = true) (wf : Γ.Formed (rules s))
    (level : (rules s).isUniverse u) (typed : ATyped (rules s) Γ.erase A (.head u)) :
    ∃ v, Classifies (rules s) Γ.erase A v ∧ ∀ w, (rules s).isUniverse w →
      (ATyped (rules s) Γ.erase A (.head w) ↔ (rules s).cumulative v w) :=
  least_level (S := setting s) (facts s) (algebra s)
    (by intro h i j a b; cases a <;> cases b <;> rfl) (complete s)
    ((directed_iff _).mp type) wf.erase level typed

/-- On the syntactically recognized fragment the checking rules and
finite proofs give exactly the same written answers. -/
theorem has_iff (type : directed A .synth = true) (term : directed x .check = true) :
    (Γ.Formed (rules s) ∧ Accepts (rules s) Γ.erase x A) ↔
      ∃ rows i, Articles.verify s (.has Γ x A) rows i = true := by
  rw [← Articles.has_iff]
  apply and_congr_right
  intro wf
  exact WrittenChecking.accepts_iff (S := setting s) (facts s) (roots s) (heads s)
    (algebra s) (by intro h i j a b; cases a <;> cases b <;> rfl) (complete s) (formed s)
    ((directed_iff _).mp type) ((directed_iff _).mp term) wf.erase

theorem equal_iff (type : directed A .synth = true) (left : directed x .check = true)
    (right : directed y .check = true) :
    (Γ.Formed (rules s) ∧ Agrees (rules s) Γ.erase x y A) ↔
      ∃ rows i, Articles.verify s (.equal Γ x y A) rows i = true := by
  rw [← Articles.equal_iff]
  apply and_congr_right
  intro wf
  exact WrittenChecking.agrees_iff (S := setting s) (facts s) (roots s) (heads s)
    (algebra s) (by intro h i j a b; cases a <;> cases b <;> rfl) (complete s) (formed s)
    ((directed_iff _).mp type) ((directed_iff _).mp left) ((directed_iff _).mp right) wf.erase

theorem from_search (type : directed A .synth = true) (term : directed x .check = true)
    (found : check s budget Γ x A = true) :
    Accepts (rules s) Γ.erase x A :=
  ((has_iff s type term).mpr (Articles.from_check s found)).2

theorem from_comparison (type : directed A .synth = true) (left : directed x .check = true)
    (right : directed y .check = true) (found : compare s budget Γ x y A = true) :
    Agrees (rules s) Γ.erase x y A :=
  ((equal_iff s type left right).mpr (Articles.from_compare s found)).2

/-- No hypothesis about the shape of the proposed proof, the
synthesis algorithm or the amount of search is needed for exclusion. -/
theorem no_bottom (nat : naturals l ∈ s.blocks) (i : LevelExpr ℕ) {p : Written 0} :
    ¬ Accepts (rules s) .nil p (.pi (.head (.sort i)) (.var 0)) := by
  intro received
  have yes := WrittenChecking.accepts (S := setting s) (facts s) (roots s)
    (heads s) (algebra s) (formed s) received .nil
  exact consistency s nat i yes.2.erase

open AppliedSpine WrittenPrefix

/-- Checking an inserted function type certifies the original
application. The named source question itself admits a proof. -/
theorem application {f F : Written n} {xs : List (Written n)}
    (route : Proposal F xs A)
    (found : check s budget Γ (spine (ATm.ascribe F f) xs) A = true) :
    AEqual (rules s) Γ.erase (spine (ATm.ascribe F f) xs) (spine f xs) A.erase ∧
    ∃ rows i, Articles.verify s (.has Γ (spine f xs) A) rows i = true := by
  obtain ⟨wf,dom,call⟩ := checked s found
  have value := AppliedSpine.recover (S := setting s) (facts s) wf.erase route call
  exact ⟨value,(Articles.has_iff s _ _ _).mp ⟨wf,dom,value.2.1⟩⟩

/-- For an equality, the other operand and result type stay fixed.
Even when the argument is unused, a call still needs a typed input. -/
theorem equation {f F : Written n} {xs : List (Written n)}
    (route : Proposal F xs A)
    (found : compare s budget Γ (spine (ATm.ascribe F f) xs) y A = true) :
    ∃ rows i, Articles.verify s (.equal Γ (spine f xs) y A) rows i = true := by
  obtain ⟨wf,dom,agree⟩ := compared s found
  have value := AppliedSpine.recover (S := setting s) (facts s) wf.erase route agree.1
  exact (Articles.equal_iff s _ _ _ _).mp ⟨wf,dom,value.symm.trans agree⟩

/-- Synthesize only a suggestion for a missing domain. A written
domain wins even if synthesis fails on the corresponding operand. -/
def suggest (budget : ℕ) (Γ : SourceContext Tower.Head n) (x : Written n) : Option (Written n) :=
  (ExecutableWrittenChecking.inferSource (setting s) (facts s) (roots s) (heads s) (algebra s)
    (formed s) (choices s) (reducer s) budget Γ x).map ATm.ofTm

def candidates (budget : ℕ) (Γ : SourceContext Tower.Head n) (f : Written n)
    (xs : List (Written n)) (A : Written n) : List (Written n) :=
  let args := xs.map fun x => (x, suggest s budget Γ x)
  [false,true].filterMap fun dep => propose dep f args A

/-- Try weakening, then abstraction. Return a visible function type,
leaving the original operands and written lambda domains untouched. -/
def guide (budget : ℕ) (Γ : SourceContext Tower.Head n) (f : Written n)
    (xs : List (Written n)) (A : Written n) (other : Option (Written n)) : Option (Written n) :=
  (candidates s budget Γ f xs A).find? fun F =>
    let term := spine (ATm.ascribe F f) xs
    match other with
    | none => check s budget Γ term A
    | some y => compare s budget Γ term y A

variable {f F : Written n} {xs : List (Written n)}

theorem candidate (mem : F ∈ candidates s budget Γ f xs A) : Proposal F xs A := by
  obtain ⟨dep,_,found⟩ := List.mem_filterMap.mp mem
  have proof := propose_sound dep found
  rw [List.map_map] at proof
  change Proposal F (xs.map id) A at proof
  rwa [List.map_id] at proof

/-- The search is exact over its two readings. Failure leaves open
the possibility of another reading or a larger reduction budget. -/
theorem guide_iff (other : Option (Written n)) :
    (guide s budget Γ f xs A other).isSome = true ↔
      ∃ dep F, propose dep f (xs.map fun x => (x,suggest s budget Γ x)) A = some F ∧
        (match other with
         | none => check s budget Γ (spine (ATm.ascribe F f) xs) A
         | some y => compare s budget Γ (spine (ATm.ascribe F f) xs) y A) = true := by
  rw [guide,List.find?_isSome]
  constructor
  · rintro ⟨U,mem,ok⟩
    obtain ⟨d,_,found⟩ := List.mem_filterMap.mp mem
    exact ⟨d,U,found,ok⟩
  · rintro ⟨d,U,found,ok⟩
    exact ⟨U,List.mem_filterMap.mpr ⟨d,by cases d <;> simp,found⟩,ok⟩

theorem guided (hit : guide s budget Γ f xs A none = some F) :
    AEqual (rules s) Γ.erase (spine (ATm.ascribe F f) xs) (spine f xs) A.erase ∧
    ∃ rows i, Articles.verify s (.has Γ (spine f xs) A) rows i = true := by
  unfold guide at hit
  have success := List.find?_some hit
  exact application s (budget := budget) (candidate s (List.mem_of_find?_eq_some hit)) success

theorem guided_eq (hit : guide s budget Γ f xs A (some y) = some F) :
    ∃ rows i, Articles.verify s (.equal Γ (spine f xs) y A) rows i = true := by
  unfold guide at hit
  have success := List.find?_some hit
  exact equation s (budget := budget) (candidate s (List.mem_of_find?_eq_some hit)) success

/-- A fresh block cannot create a proof of an old directed question.
The context must be admitted, but neither a derivation of the expected
type nor a previous positive answer is required. Names in annotations
belong to the question just as names in the body do. -/
theorem stable {t : Library l} (inc : s.blocks ⊆ t.blocks)
    (wf : Γ.Formed (rules s)) (type : directed A .synth = true)
    (term : directed x .check = true)
    (src : Supported (fun k => known s k) x) (target : Supported (fun k => known s k) A) :
    (∃ ds i, Articles.verify s (.has Γ x A) ds i = true) ↔
      ∃ ds i, Articles.verify t (.has Γ x A) ds i = true := by
  constructor
  · rintro ⟨ds,i,h⟩
    exact ⟨ds,i,DeclarativeArticles.graph_mono (extension s inc) h⟩
  · intro yes
    have read := ((has_iff t type term).mpr yes).2
    exact (has_iff s type term).mp ⟨wf,
      (accepts_change (on_extension s inc) (.formed wf.erase) src target).mpr read⟩

theorem stable_eq {t : Library l} (inc : s.blocks ⊆ t.blocks)
    (wf : Γ.Formed (rules s)) (type : directed A .synth = true)
    (left : directed x .check = true) (right : directed y .check = true)
    (hx : Supported (fun k => known s k) x) (hy : Supported (fun k => known s k) y)
    (target : Supported (fun k => known s k) A) :
    (∃ ds i, Articles.verify s (.equal Γ x y A) ds i = true) ↔
      ∃ ds i, Articles.verify t (.equal Γ x y A) ds i = true := by
  constructor
  · rintro ⟨ds,i,h⟩
    exact ⟨ds,i,DeclarativeArticles.graph_mono (extension s inc) h⟩
  · intro yes
    have read := ((equal_iff t type left right).mpr yes).2
    exact (equal_iff s type left right).mp ⟨wf,
      (agrees_change (on_extension s inc) (.formed wf.erase) hx hy target).mpr read⟩

def contextNames : {n : ℕ} → SourceContext Tower.Head n → List DeclName
  | _, .nil => []
  | _, .snoc Γ W => contextNames Γ ++ names W

def contextDirected : {n : ℕ} → SourceContext Tower.Head n → Bool
  | _, .nil => true
  | _, .snoc Γ W => contextDirected Γ && directed W .synth

theorem context_supported (wf : Γ.Formed (rules s)) :
    (contextNames Γ).all (known s) = true := by
  induction wf with
  | nil => rfl
  | snoc _ dom _ ih =>
    rw [contextNames,List.all_append,Bool.and_eq_true]
    exact ⟨ih,(names_iff (known s)).mpr (supported_of_typed dom)⟩

/-- Retract an entire written context, including its type annotations.
Each type can be read at a possibly smaller universe than the supplied one. -/
theorem recover_context {t : Library l} (inc : s.blocks ⊆ t.blocks)
    (wf : Γ.Formed (rules t)) (shape : contextDirected Γ = true)
    (old : (contextNames Γ).all (known s) = true) : Γ.Formed (rules s) := by
  induction wf with
  | nil => exact .nil
  | @snoc _ prev W u base dom level ih =>
    rw [contextDirected,Bool.and_eq_true] at shape
    rw [contextNames,List.all_append,Bool.and_eq_true] at old
    have previous := ih shape.1 old.1
    obtain ⟨v,⟨D,run,red,univ⟩,_⟩ := levels t shape.2 base level dom
    have agree := (on_extension s inc).symm
    obtain ⟨read,within⟩ := run.change agree (.formed previous.erase)
      ((names_iff (known s)).mp old.2) (fun e => nomatch e)
    have result : Classifies (rules s) prev.erase W v :=
      ⟨D,read,(agree.path red within).1,univ⟩
    exact .snoc previous (classifies (S := setting s) (facts s) (roots s) (heads s)
      (algebra s) (formed s) result previous.erase) univ

/-- A proof known to exist after installing fresh blocks has an
earlier counterpart exactly when the written question, including its
context, uses earlier names. No restriction is placed on auxiliary
names or unused rows in the later proof. -/
theorem return_iff {t : Library l} (inc : s.blocks ⊆ t.blocks)
    (shape : contextDirected Γ = true) (type : directed A .synth = true)
    (term : directed x .check = true)
    (later : ∃ ds i, Articles.verify t (.has Γ x A) ds i = true) :
    (∃ ds i, Articles.verify s (.has Γ x A) ds i = true) ↔
      (contextNames Γ ++ names x ++ names A).all (known s) = true := by
  simp only [List.all_append,Bool.and_eq_true,names_iff]
  constructor
  · intro yes
    obtain ⟨wf,⟨_,_,dom⟩,typed⟩ := (Articles.has_iff s _ _ _).mpr yes
    exact ⟨⟨context_supported s wf,supported_of_typed typed⟩,supported_of_typed dom⟩
  · rintro ⟨⟨ctx,hx⟩,hA⟩
    have wf := recover_context s inc ((Articles.has_iff t _ _ _).mpr later).1 shape ctx
    exact (stable s inc wf type term hx hA).mpr later

theorem return_eq_iff {t : Library l} (inc : s.blocks ⊆ t.blocks)
    (shape : contextDirected Γ = true) (type : directed A .synth = true)
    (left : directed x .check = true) (right : directed y .check = true)
    (later : ∃ ds i, Articles.verify t (.equal Γ x y A) ds i = true) :
    (∃ ds i, Articles.verify s (.equal Γ x y A) ds i = true) ↔
      (contextNames Γ ++ names x ++ names y ++ names A).all (known s) = true := by
  simp only [List.all_append,Bool.and_eq_true,names_iff]
  constructor
  · intro yes
    obtain ⟨wf,⟨_,_,dom⟩,eq⟩ := (Articles.equal_iff s _ _ _ _).mpr yes
    exact ⟨⟨⟨context_supported s wf,supported_of_typed eq.1⟩,
      supported_of_typed eq.2.1⟩,supported_of_typed dom⟩
  · rintro ⟨⟨⟨ctx,hx⟩,hy⟩,hA⟩
    have wf := recover_context s inc ((Articles.equal_iff t _ _ _ _).mpr later).1 shape ctx
    exact (stable_eq s inc wf type left right hx hy hA).mpr later

end Reading

namespace Examples

open NumbersWithFamilies.Examples (library bit tree)

def instance₀ := library NumbersWithIdentity.Examples.levels0

def branch : ATm Tower.Head 0 :=
  .app (.app (.const `fork) (.const `leaf)) (.const `leaf)

/-- The method receives both children, followed by both recursive
results. It returns the second result. -/
def inspect (x : ATm Tower.Head 0) : ATm Tower.Head 0 :=
  .app (.app (.app (.app (.const `treeRec) (.lamBare (.const `Bit))) (.const `on))
    (.lamBare (.lamBare (.lamBare (.lamBare (.var 0)))))) x

theorem computes :
    compare instance₀ 48 .nil (inspect branch) (.const `on) (.const `Bit) = true := by
  decide +kernel

theorem changed :
    compare instance₀ 48 .nil (inspect branch) (.const `off) (.const `Bit) = false := by
  decide +kernel

theorem wrong_method :
    check instance₀ 48 .nil
      (.app (.app (.app (.app (.const `treeRec) (.lamBare (.const `Bit))) (.const `on))
          (.lamBare (.lamBare (.lamBare (.lamBare (.var 3)))))) (.const `leaf))
      (.const `Bit) = false := by
  decide +kernel

open ExecutableNumbersWithFamilies.Declaration
open TowerNumbersModel (num zero succ)

def palette : Source :=
  ⟨`Colour,`select,[ (`red,.const `Colour), (`blue,.const `Colour) ],.const 0,.const 1⟩

def paint (type : Written 0) : Source :=
  ⟨`Paint,`foldPaint,
    [(`stop,.const `Paint),(`coat,.pi type (.pi (.const `Paint) (.const `Paint)))],.const 0,.const 0⟩

def base := Library.numbers NumbersWithIdentity.Examples.levels0

namespace Domains

open WrittenChecking

def number : Written 0 := .const num
def sort : Written 0 := .head (.sort (.const 0))
def function (A : Written 0) : Written 0 :=
  .lamTyped A (.pair (.var 0) (.refl (.var 0)))
def target : Written 0 := .sigma number (.id (.const num) (.var 0) (.var 0))
def arrow : Written 0 := .pi number (ATm.rename wk target)
def direct : Written 0 := .app (function number) (.const zero)
def guided : Written 0 := .app (ATm.ascribe arrow (function number)) (.const zero)

theorem recognized :
    directed arrow .synth = true ∧ directed (function number) .check = true ∧
    directed (function number) .synth = false ∧ directed direct .check = false ∧
    directed guided .check = true := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- Synthesis has assigned a constant second fibre. Reading the
lambda at the product supplied by the caller recovers the family.
An article for the original application exists despite the miss. -/
theorem dependent_result :
    check base 48 .nil direct target = false ∧ check base 48 .nil guided target = true ∧
    ∃ rows i, Articles.verify base (.has .nil direct target) rows i = true := by
  have candidate : check base 48 .nil guided target = true := by decide +kernel
  have route : AppliedSpine.Proposal arrow [.const zero] target :=
    .cons false (.nil _)
  exact ⟨by decide +kernel,candidate,(Reading.application base (f := function number)
    (Γ := .nil) (budget := 48) route candidate).2⟩

/-- Equal erasures do not justify substituting a different domain.
The second term cannot have this type by any checking or proof route. -/
theorem changed_domain :
    (function number).erase = (function sort).erase ∧
    Accepts (rules base) .nil (function number) arrow ∧
    ¬ ∃ rows i, Articles.verify base (.has .nil (function sort) arrow) rows i = true := by
  have good : check base 48 .nil (function number) arrow = true := by decide +kernel
  refine ⟨rfl,Reading.from_search base recognized.1 recognized.2.1 good,?_⟩
  intro wrong
  have typed := ((Articles.has_iff base _ _ _).mpr wrong).2.2
  have domain := ATyped.writtenDomains_agree (S := setting base) (facts base) .nil
    (checked base good).2.2 typed
  have nat : naturals NumbersWithIdentity.Examples.levels0 ∈ base.blocks := List.mem_cons_self ..
  exact TypeEq.inductive_ne_head (facts base) (role base (head_mem base nat)) .nil domain

/-- The result really needs to depend on A. Its first component
has type A and the second proves reflexivity at that same type. -/
def poly : Written 0 := .lamTyped sort
  (.lamTyped (.var 0) (.pair (.var 0) (.refl (.var 0))))

def zeroPair : Written 0 := .pair (.const zero) (.refl (.const zero))

theorem lifted_result :
    (Reading.guide base 48 .nil poly [number,.const zero] target (some zeroPair)).isSome = true ∧
    ∃ rows i, Articles.verify base
      (.equal .nil (.app (.app poly number) (.const zero)) zeroPair target) rows i = true := by
  have found :
      (Reading.guide base 48 .nil poly [number,.const zero] target (some zeroPair)).isSome =
        true := by decide +kernel
  obtain ⟨_,chosen⟩ := Option.isSome_iff_exists.mp found
  exact ⟨found,Reading.guided_eq base chosen⟩

theorem bare_and_written :
    (Reading.guide base 48 .nil (.lamBare (.pair (.var 0) (.refl (.var 0))))
      [.const zero] target none).isSome = true ∧
    (Reading.guide base 48 .nil (function sort) [.const zero] target none).isSome = false ∧
    (Reading.guide base 48 .nil (function number) [.const zero] target
      (some (.pair (.const zero) (.refl (.app (.const succ) (.const zero)))))).isSome = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

/-- The extra domain is needed only to type an unused function
argument. Both the erased call and its requested result are old. -/
def discard : Written 0 :=
  .app (.lamTyped (.pi (.const `Bit) (.const num)) (.const zero)) (.lamBare (.const zero))

theorem hidden_name :
    directed discard .check = true ∧ UsesOnly (fun k => known base k) discard.erase ∧
    ¬ Supported (fun k => known base k) discard ∧
    (¬ ∃ ds i, Articles.verify base (.has .nil discard number) ds i = true) ∧
    ∃ ds i, Articles.verify instance₀ (.has .nil discard number) ds i = true := by
  have absent : (rules base).constantType `Bit = none := by decide +kernel
  have missing : ¬ known base `Bit := by simp [known,absent]
  have present : known base zero := by unfold known; decide +kernel
  have used : UsesOnly (fun k => known base k) (Tm.const (Head := Tower.Head) (n := 1) zero) :=
    UsesOnly.const.mpr present
  refine ⟨by decide +kernel,UsesOnly.app.mpr ⟨used,used⟩,fun old => missing old.1.1.1,?_,?_⟩
  · intro proof
    have typed := ((Articles.has_iff base _ _ _).mpr proof).2.2
    obtain ⟨_,_,fn,_,_⟩ := typed.generation
    obtain ⟨_,_,_,_,dom,_,_,_,_,_,_⟩ := fn.generation
    obtain ⟨_,_,_,bitType,_,_,_,_,_⟩ := dom.generation
    obtain ⟨_,_,lookup,_,_,_⟩ := bitType.generation
    rw [absent] at lookup
    contradiction
  · exact Articles.from_check instance₀ (budget := 48) (by decide +kernel)

end Domains

/-- The answer of an earlier recursor supplies the stored field type. -/
def selected : Written 0 :=
  .app (.app (.app (.app (.const `select) (.lamBare (.head (.sort (.const 0)))))
    (.const num)) (.const `Colour)) (.const `red)

def shade (x : Written 0) : Written 0 :=
  .app (.app (.app (.app (.const `foldPaint) (.lamBare (.const num))) (.const zero))
    (.lamBare (.lamBare (.lamBare (.var 2)))))
    (.app (.app (.const `coat) x) (.const `stop))

def uses (x : Written 0) : Bool :=
  match load base 48 [palette,paint selected] with
  | none => false
  | some s => compare s 48 .nil (shade x) x (.const num)

theorem earlier_computation : uses (.app (.const succ) (.const zero)) = true := by
  decide +kernel

theorem wrong_payload : uses (.const `red) = false := by
  decide +kernel

theorem forward_reference : (load base 48 [paint selected,palette]).isSome = false := by
  decide +kernel

theorem name_collision : (load base 48 [palette,palette]).isSome = false := by
  decide +kernel

/-- A raw list of independent fields cannot express this signature.
The elaborating reader below checks it with its dependencies intact. -/
theorem prior_field_reference :
    (install base 48 ⟨`Marked,`readMark,
      [(`mark, .pi (.const num) (.pi (.id (.const num) (.var 0) (.var 0)) (.const `Marked)))],
       .const 0,.const 0⟩).isSome = false := by
  decide +kernel

def annotated (D : Written 0) : Written 0 :=
  .app (.lamTyped D (.const num)) (.const zero)

theorem annotations_matter :
    (annotated (.const num)).erase = (annotated (.head (.sort (.const 0)))).erase ∧
    (install base 48 (paint (annotated (.const num)))).isSome = true ∧
    (install base 48 (paint (annotated (.head (.sort (.const 0)))))).isSome = false := by
  refine ⟨rfl,?_,?_⟩ <;> decide +kernel

open Articles
open TowerNumbersModel (u)

def row {ts ps q} (r : DeclarativeArticles.Rule Tower.Head ts ps q) (parents : List ℕ) : Row :=
  ⟨q,⟨ts,ps,q,r⟩,parents,0⟩

def same (v A : DeclName) : Claim :=
  .equal .nil (.const v) (.const v) (.const A)

/-- A nullary constructor has the declared type and equals itself.
Two rows read the same formation proof; the conclusion uses both
the written typing and its unannotated counterpart. -/
def diagram (v A : DeclName) (parents : List ℕ) : List Row :=
  let w := ExecutableTowerChoices.headTarget u
  [row .empty [],
   row (.headType (Γ := .nil) (h := u) (u := w)) [],
   row (.const (Γ := .nil) (name := A) (type := .head u) (u := w)) [1],
   row (.writtenConst (Γ := .nil) (name := A) (type := .head u) (u := w)) [1],
   row (.writtenConst (Γ := .nil) (name := v) (type := .const A) (u := u)) [2],
   row (.judge (Γ := .nil) (x := .const v) (A := .const A) (u := u)) [0,3,4],
   row (.const (Γ := .nil) (name := v) (type := .const A) (u := u)) [2],
   row (.refl (Γ := .nil) (a := .const v) (A := .const A)) [6],
   row (.compare (Γ := .nil) (x := .const v) (y := .const v) (A := .const A)) parents]

theorem shared_article :
    verify base (same zero num) (diagram zero num [5,4,7]) 8 = true ∧
    verify instance₀ (same zero num) (diagram zero num [5,4,7]) 8 = true := by
  constructor <;> decide +kernel

theorem revised_article :
    verify instance₀ (same `on `Bit) (diagram `on `Bit [5,4,7]) 8 = true ∧
    verify base (same `on `Bit) (diagram `on `Bit [5,4,7]) 8 = false ∧
    verify instance₀ (same `on num) (diagram `on num [5,4,7]) 8 = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem graph_neighbours :
    verify base (same zero num) (diagram zero num [4,5,7]) 8 = false ∧
    verify base (same zero num) (diagram zero num [5,4,8]) 8 = false ∧
    verify base (same zero num) (diagram zero num [5,4]) 8 = false ∧
    verify base (same zero num) (diagram zero num [5,4,7]) 7 = false ∧
    verify base (same succ num) (diagram zero num [5,4,7]) 8 = false := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- A proof of a number equation archived with a later, unrelated
formation proof for Bit. The latter cites the shared universe row. -/
def together (ref : ℕ) : List Row :=
  diagram zero num [5,4,7] ++
    [row (.const (Γ := .nil) (name := `Bit) (type := .head u)
      (u := ExecutableTowerChoices.headTarget u)) [ref]]

theorem only_needed :
    verify instance₀ (same zero num) (together 1) 8 = true ∧
    verify base (same zero num) (together 1) 8 = false ∧
    Articles.send instance₀ base (same zero num) (together 1) 8 = true ∧
    Articles.send instance₀ base (same zero num) (together 2) 8 = false ∧
    Articles.send instance₀ base (same `on `Bit) (diagram `on `Bit [5,4,7]) 8 = false ∧
    Articles.send instance₀ base (same succ num) (together 1) 8 = false := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- The second field is a proof about the first. The recursive child
and its induction hypothesis follow both stored fields. -/
def report : Source :=
  ⟨`Series,`foldSeries,
    [(`stop,.const `Series),
     (`add,.pi (.const num) (.pi (.id (.const num) (.var 0) (.var 0))
         (.pi (.const `Series) (.const `Series))))],.const 0,.const 0⟩

def one : Written 0 := .app (.const succ) (.const zero)

def series (witness result : Written 0) : Bool :=
  match elaborate base 40 report with
  | some ([(_, _),(_,p)],lib) =>
    let subject : Written 0 :=
      .app (.app (.app (p.ascribed `add) one) witness) (.const `stop)
    let method : Written 0 := .lamTyped (.const num)
      (.lamTyped (.id (.const num) (.var 0) (.var 0))
        (.lamTyped (.const `Series) (.lamTyped (.const num) (.var 3))))
    let term : Written 0 := .app (.app (.app (.app (.const `foldSeries)
      (.lamBare (.const num))) (.const zero)) (p.writeMethod method)) subject
    compare lib 80 .nil term result (.const num)
  | _ => false

theorem computed_field : series (.refl one) one = true := by decide +kernel

theorem altered_field :
    series (.refl (.const zero)) one = false ∧ series (.refl one) (.const zero) = false := by
  constructor <;> decide +kernel

def invalidDomain (term : Written 1) : Source :=
  ⟨`Stated,`foldStated,[(`say,.pi (.const num) (.pi term (.const `Stated)))],.const 0,.const 0⟩

theorem demands_formation :
    (elaborate base 40 (invalidDomain (.id (.const num) (.var 0) (.var 0)))).isSome = true ∧
    (elaborate base 40 (invalidDomain (.id (.const num) (.var 0) (.const num)))).isSome = false ∧
    (elaborate base 40 (invalidDomain (.head (.sort (.const 0))))).isSome = false := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

end Examples

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ExecutableNumbersWithFamilies
