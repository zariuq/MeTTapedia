module

public import Mettapedia.Languages.MeTTa.Relay.InductionArticle
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstructorFormation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithIdentity

/-!
# A signature as a dependent context

Resolve a declaration against the names that precede it. A family adds
one variable for its kind. All of its constructors are read in this
same context. When they are offered to later declarations, weakening
accounts for sibling slots. No constructor is in scope in any peer's
type. A definition needs a body; representing its later uses by a slot
does not license a definitional equation.

This is formation of the interface. An interpretation still has to
supply its entries. In particular a formal family variable is not the
construction of an inductive model or a computation rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.SignatureFormation

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality TypedEquality.Normalization
open ConstructorFormation

variable {n m : Nat}

abbrev Names (n : Nat) := DeclName → Option (Fin n)

def push (env : Names n) (x : DeclName) : Names (n+1) :=
  fun y => if y = x then some 0 else (env y).map Fin.succ

def up (env : Names n) : Names (n+1) := fun y => (env y).map Fin.succ

def sortAt (i : Nat) : Tower.Head := .sort (.const i)

def builtin (x : DeclName) : Option DeclName :=
  if x = `Nat then some TowerNumbersModel.num
  else if x = `zero then some TowerNumbersModel.zero
  else if x = `succ then some TowerNumbersModel.succ
  else if x = `J then some NumbersWithIdentity.J
  else if x = `IndG then some TowerNumbersModel.numRec
  else none

def resolve (env : Names n) (x : DeclName) : Option (Tm Tower.Head n) :=
  match builtin x with
  | some k => some (.const k)
  | none => (env x).map Tm.var

/-- Adding a fresh name preserves the resolution of every other name
up to weakening, including an unsuccessful lookup. -/
theorem older (env : Names n) {x y : DeclName} (other : y ≠ x) :
    resolve (push env x) y = (resolve env y).map (rename wk) := by
  simp only [resolve,push,ite_eq_right other]
  cases builtin y <;> cases env y <;> rfl

theorem newest (env : Names n) (x : DeclName) (fresh : builtin x = none) :
    resolve (push env x) x = some (.var 0) := by
  simp [resolve,fresh,push]

/-- Local variables and global references travel through distinct
maps. Under a binder, only the former acquires a new variable. -/
def bindNames : {m n : Nat} → Names n → Ren m n → Tm Nat m → Option (Tm Tower.Head n)
  | _,_,_,ρ,.var i => some (.var (ρ i))
  | _,_,env,_,.const name => resolve env name
  | _,_,_,_,.head i => some (.head (sortAt i))
  | _,_,env,ρ,.pi a b => do
    return .pi (← bindNames env ρ a) (← bindNames (up env) (liftRen ρ) b)
  | _,_,env,ρ,.sigma a b => do
    return .sigma (← bindNames env ρ a) (← bindNames (up env) (liftRen ρ) b)
  | _,_,env,ρ,.id a x y => do
    return .id (← bindNames env ρ a) (← bindNames env ρ x) (← bindNames env ρ y)
  | _,_,env,ρ,.lam t => do return .lam (← bindNames (up env) (liftRen ρ) t)
  | _,_,env,ρ,.app f a => do return .app (← bindNames env ρ f) (← bindNames env ρ a)
  | _,_,env,ρ,.pair a b => do return .pair (← bindNames env ρ a) (← bindNames env ρ b)
  | _,_,env,ρ,.fst x => do return .fst (← bindNames env ρ x)
  | _,_,env,ρ,.snd x => do return .snd (← bindNames env ρ x)
  | _,_,env,ρ,.refl x => do return .refl (← bindNames env ρ x)

def read (env : Names n) := bindNames env (Fin.elim0 : Ren 0 n)

variable {k : Nat} {left : Names n} {right : Names m}

def Keeps (left : Names n) (right : Names m) (ρ : Ren n m) :=
  ∀ x t, resolve left x = some t → resolve right x = some (rename ρ t)

theorem Keeps.upward {ρ : Ren n m} (h : Keeps left right ρ) :
    Keeps (up left) (up right) (liftRen ρ) := by
  intro x t readAt
  have move (d : Nat) (env : Names d) :
      resolve (up env) x = (resolve env x).map (rename wk) := by
    cases e : builtin x <;> cases f : env x <;> simp [up,resolve,e,f,rename,wk]
  rw [move] at readAt ⊢
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp readAt
  rw [h x v hv, Option.map_some, rename_comp,rename_comp]
  rfl

theorem Keeps.extend {x : DeclName} (newName : resolve left x = none) :
    Keeps left (push left x) wk := by
  intro y t atY
  have other : y ≠ x := by rintro rfl; rw [newName] at atY; contradiction
  rw [older left other, atY]
  rfl

theorem bindNames_rename {ρ : Ren n m} (h : Keeps left right ρ)
    (ι : Ren k n) (t : Tm Nat k) {a : Tm Tower.Head n}
    (found : bindNames left ι t = some a) :
    bindNames right (fun i => ρ (ι i)) t = some (rename ρ a) := by
  have under {a b c : Nat} (σ : Ren b c) (τ : Ren a b) :
      liftRen (fun i => σ (τ i)) = fun i => liftRen σ (liftRen τ i) := by
    funext i; cases i using Fin.cases <;> rfl
  induction t generalizing m n with
  | var | head => simp [bindNames] at found; subst a; rfl
  | const x => exact h x a found
  | pi _ _ l r | sigma _ _ l r =>
    simp [bindNames, Option.bind_eq_some_iff] at found
    obtain ⟨_,hl,_,hr,rfl⟩ := found
    rw [bindNames,rename,under ρ ι,l h _ hl,r h.upward _ hr]
    rfl
  | app _ _ l r | pair _ _ l r =>
    simp [bindNames, Option.bind_eq_some_iff] at found
    obtain ⟨_,hl,_,hr,rfl⟩ := found
    simp [bindNames,rename,l h _ hl,r h _ hr]
  | id _ _ _ l r s =>
    simp [bindNames, Option.bind_eq_some_iff] at found
    obtain ⟨_,hl,_,hr,_,hs,rfl⟩ := found
    simp [bindNames,rename,l h _ hl,r h _ hr,s h _ hs]
  | lam _ ih =>
    simp [bindNames, Option.bind_eq_some_iff] at found
    obtain ⟨_,hx,rfl⟩ := found
    rw [bindNames,rename,under ρ ι,ih h.upward _ hx]
    rfl
  | fst _ ih | snd _ ih | refl _ ih =>
    simp [bindNames, Option.bind_eq_some_iff] at found
    obtain ⟨_,hx,rfl⟩ := found
    simp [bindNames,rename,ih h _ hx]

structure Frame where
  size : Nat
  context : Ctx Tower.Head size
  names : Names size

def Frame.empty : Frame := ⟨0,.nil,fun _ => none⟩

def Frame.add (s : Frame) (key : DeclName) (A : Tm Tower.Head s.size) : Frame :=
  ⟨s.size+1,.snoc s.context A,push s.names key⟩

def Extension (s t : Frame) : Prop :=
  ∃ ρ, CtxRen s.context t.context ρ ∧ Keeps s.names t.names ρ

theorem Extension.start (s : Frame) : Extension s s :=
  ⟨idRen,CtxRen.id _,by intro x t h; rwa [rename_id]⟩

theorem Extension.add (s : Frame) {key : DeclName} (fresh : resolve s.names key = none)
    (A : Tm Tower.Head s.size) : Extension s (s.add key A) :=
  ⟨wk,CtxRen.wk _ _,Keeps.extend fresh⟩

theorem Extension.trans {s t v : Frame} (st : Extension s t) (tv : Extension t v) :
    Extension s v := by
  obtain ⟨ρ,ctx,k⟩ := st
  obtain ⟨τ,ctx',k'⟩ := tv
  refine ⟨_,CtxRen.comp ctx ctx',fun x a ha => ?_⟩
  rw [k' x _ (k x a ha),rename_comp]

/-- A name denotes one slot. Reading its written declaration type in
this same context gives exactly the slot's type. -/
def Declared (s : Frame) (key : DeclName) (A : Tm Nat 0) : Prop :=
  ∃ i, resolve s.names key = some (.var i) ∧ read s.names A = some (s.context.lookup i)

theorem read_rename {ρ : Ren n m} (k : Keeps left right ρ) (x : Tm Nat 0)
    {t : Tm Tower.Head n} (got : read left x = some t) :
    read right x = some (rename ρ t) := by
  have e : (fun i : Fin 0 => ρ (Fin.elim0 i)) = Fin.elim0 := by funext i; exact i.elim0
  have h := bindNames_rename k Fin.elim0 x got
  rwa [e] at h

variable {s t v : Frame} {x : DeclName} {A : Tm Nat 0}

theorem Declared.kept (old : Declared s x A) (more : Extension s t) : Declared t x A := by
  obtain ⟨i,name,ty⟩ := old
  obtain ⟨ρ,ctx,k⟩ := more
  refine ⟨ρ i,k x _ name,?_⟩
  rw [ctx i]
  exact read_rename k A ty

theorem Declared.add {T : Tm Tower.Head s.size} (fresh : resolve s.names x = none)
    (readType : read s.names A = some T) : Declared (s.add x T) x A := by
  have free : builtin x = none := by
    unfold resolve at fresh
    split at fresh <;> first | assumption | contradiction
  exact ⟨(0 : Fin (s.size+1)),newest s.names x free,read_rename (Keeps.extend fresh) A readType⟩

theorem Declared.use {Q : Rules Tower.Head} {σ : Sub Tower.Head s.size m}
    {Γ : Ctx Tower.Head m} (known : Declared s x A) (env : SubstMor Q s.context Γ σ) :
    ∃ i B, resolve s.names x = some (.var i) ∧ read s.names A = some B ∧
      Typed Q Γ (σ i) (subst σ B) := by
  obtain ⟨i,name,ty⟩ := known
  exact ⟨i,_,name,ty,env i⟩

open InductionArticle

/-- All bodies resolve at the family alone. The extra slots introduced
during the walk are used only to *weaken* the results of these checks. -/
inductive Rows (Q : Rules Tower.Head) (u : Tower.Head) (params : Nat) (origin : Frame) :
    Frame → List Entry → Frame → Prop where
  | empty {s : Frame} : Rows Q u params origin s [] s
  | next {s t : Frame} {row : Entry} {rest : List Entry}
      {T : Tm Tower.Head origin.size} {ρ : Ren origin.size s.size} :
      resolve s.names row.label = none → read origin.names row.body = some T →
      Sized Q u params row.printed.length origin.context T →
      CtxRen origin.context s.context ρ → Keeps origin.names s.names ρ →
      Rows Q u params origin (s.add row.label (rename ρ T)) rest t →
      Rows Q u params origin s (row :: rest) t

variable {Q : Rules Tower.Head} {u : Tower.Head} {params : Nat}
    {origin : Frame} {rows : List Entry}

theorem Rows.extension (valid : Rows Q u params origin s rows t) : Extension s t := by
  induction valid with
  | empty => exact Extension.start _
  | next fresh _ _ _ _ _ tail => exact (Extension.add _ fresh _).trans tail

theorem Rows.formed (levels : LevelModel Q Nat) (hu : Q.isUniverse u)
    (valid : Rows Q u params origin s rows t) (prefixOK : CtxFormed Q s.context) :
    CtxFormed Q t.context := by
  induction valid with
  | empty => exact prefixOK
  | next _ _ small lift _ _ ih =>
    exact ih (.snoc prefixOK ((small.rename lift).formed levels hu))

theorem Rows.entry (valid : Rows Q u params origin s rows t) {e : Entry} (inside : e ∈ rows) :
    Declared t e.label e.body ∧
      ∃ U, read origin.names e.body = some U ∧
        Sized Q u params e.printed.length origin.context U := by
  induction valid with
  | empty => cases inside
  | next fresh written small _ names more ih =>
    rcases List.mem_cons.mp inside with rfl | tail
    · exact ⟨(Declared.add fresh (read_rename names _ written)).kept more.extension,
        _,written,small⟩
    · exact ih tail

/-- The ceiling belongs to the result of the family kind, not the
universe of the whole dependent product. -/
def ceiling : {n : Nat} → Tm Nat n → Option Nat
  | _, .pi _ tail => ceiling tail
  | _, .head i => some i
  | _, _ => none

inductive Family (Q : Rules Tower.Head) (s : Frame) (d : Article) : Frame → Prop where
  | intro {K : Tm Tower.Head s.size} {level : Nat} {t : Frame} :
      Valid d → resolve s.names d.name = none → ceiling d.kind = some level →
      read s.names d.kind = some K → IsType Q s.context K → Q.isUniverse (sortAt level) →
      Rows Q (sortAt level) d.params (s.add d.name K) (s.add d.name K) d.constructors t →
      Family Q s d t

variable {d : Article}

theorem Family.extension (ok : Family Q s d t) : Extension s t := by
  cases ok with
  | intro _ fresh _ _ _ _ members => exact (Extension.add _ fresh _).trans members.extension

theorem Family.formed (levels : LevelModel Q Nat)
    (ok : Family Q s d t) (good : CtxFormed Q s.context) : CtxFormed Q t.context := by
  cases ok with
  | intro _ _ _ _ kind hu members => exact members.formed levels hu (.snoc good kind)

theorem Family.declared (ok : Family Q s d t) : Declared t d.name d.kind := by
  cases ok with
  | intro _ fresh _ written _ _ members =>
    exact (Declared.add fresh written).kept members.extension

/-- A public constructor remains typed, with the same parameter and
field boundary, in any typed interpretation of an extended signature.
The positional plan is always read from the original declaration. -/
theorem Family.realize (ok : Family Q s d t) (after : Extension t v) {e : Entry}
    (inside : e ∈ d.constructors) {σ : Sub Tower.Head v.size m} {Γ : Ctx Tower.Head m}
    (env : SubstMor Q v.context Γ σ) :
    Valid d ∧ ∃ i U level, resolve v.names e.label = some (.var i) ∧
      read v.names e.body = some U ∧ ceiling d.kind = some level ∧
      Typed Q Γ (σ i) (subst σ U) ∧
      Sized Q (sortAt level) d.params e.printed.length Γ (subst σ U) := by
  cases ok with
  | intro valid _ limit _ _ _ members =>
    obtain ⟨known,U,written,small⟩ := members.entry inside
    obtain ⟨i,B,named,readB,typed⟩ := (known.kept after).use env
    obtain ⟨ρ,lift,names⟩ := members.extension.trans after
    have same := read_rename names _ written
    rw [readB,Option.some.injEq] at same
    subst B
    exact ⟨valid,i,_,_,named,readB,limit,typed,(small.rename lift).substitute env⟩

section Bounds
variable {ls : NumbersWithIdentity.Levels}
local notation "Core" => NumbersWithIdentity.rules ls
local notation "World" => NumbersWithIdentity.setting ls

/-- Conversion and cumulativity can only raise a universe assignment. -/
theorem raised {Γ : Ctx Tower.Head n} {a b : Tower.Head}
    (good : CtxFormed Core Γ) (leftSort : (Core).isUniverse a) (rightSort : (Core).isUniverse b)
    (le : TypeLe Core Γ (.head a) (.head b)) :
    (World).levels.level a ≤ (World).levels.level b := by
  have facts := NumbersWithIdentity.facts ls
  have atB := IsType.head_of_universe (S := World) (Γ := Γ) rightSort
  obtain ⟨v,_,eq,widen⟩ := Below.universe_source (S := World) facts
    (TypeLe.toBelow le atB) good leftSort
    (IsType.refl (IsType.head_of_universe (S := World) leftSort))
  rwa [← (HeadSame.level (World).levels (TypeEq.head_injective facts eq good)).2] at widen

/-- A structural lower bound. Unknown heads contribute zero. A product
or sum has to accommodate both components; identity formation has to
accommodate the carrier, not the levels of the endpoint terms. -/
def minimum : {n : Nat} → Tm Tower.Head n → Nat
  | _,.head (.sort i) => (TowerModel.levels (L := Nat) (fun _ => 0)).level (.sort i) + 1
  | _,.pi a b | _,.sigma a b => max (minimum a) (minimum b)
  | _,.id a _ _ => minimum a
  | _,_ => 0

theorem minimum_le {Γ : Ctx Tower.Head n} {a : Tm Tower.Head n} {level : Tower.Head}
    (good : CtxFormed Core Γ) (hu : (Core).isUniverse level) (typed : Typed Core Γ a (.head level)) :
    minimum a ≤ (World).levels.level level := by
  induction a generalizing level with
  | head h =>
    cases h with
    | legacyGround => exact Nat.zero_le _
    | sort i =>
      obtain ⟨_,step,le⟩ := Typed.generation typed
      have info := (World).levels.universe_typing (LevelTower.IsUniverse.sort i) step
      have bound := raised good info.1 hu le
      rw [info.2] at bound
      exact bound
  | pi _ _ left right | sigma _ _ left right =>
    obtain ⟨_,_,_,a,ha,b,hb,join,le⟩ := Typed.generation typed
    have pair := (World).levels.join_level join
    have bound := raised good pair.1 hu le
    rw [pair.2] at bound
    rw [minimum]
    exact le_trans (max_le_max (left good ha a) (right (.snoc good ⟨_,ha,a⟩) hb b)) bound
  | id _ _ _ carrier _ _ =>
    obtain ⟨_,a,ha,_,_,le⟩ := Typed.generation typed
    exact le_trans (carrier good ha a) (raised good ha hu le)
  | _ => exact Nat.zero_le _

theorem sort_bound {Γ : Ctx Tower.Head n} {i j : Nat} (good : CtxFormed Core Γ)
    (typed : Typed Core Γ (.head (sortAt i)) (.head (sortAt j))) : i < j :=
  minimum_le good (LevelTower.IsUniverse.sort _) typed

/-- Ignore precisely the parameter prefix; inspect the stored suffix. -/
def storageFloor : Nat → Nat → {n : Nat} → Tm Tower.Head n → Nat
  | p+1,d,_,.pi _ b => storageFloor p d b
  | 0,d+1,_,.pi a b => max (minimum a) (storageFloor 0 d b)
  | _,_,_,_ => 0

theorem storageFloor_le {Γ : Ctx Tower.Head n} {T : Tm Tower.Head n} {u : Tower.Head}
    {p d : Nat} (good : CtxFormed Core Γ) (hu : (Core).isUniverse u)
    (accepted : Sized Core u p d Γ T) :
    storageFloor p d T ≤ (World).levels.level u := by
  induction accepted with
  | target _ => simp [storageFloor]
  | parameter a _ tail =>
    rw [storageFloor]
    exact tail (.snoc good a)
  | field a _ tail =>
    rw [storageFloor]
    exact max_le (minimum_le good hu a) (tail (.snoc good ⟨_,hu,a⟩))

theorem storage_impossible {Γ : Ctx Tower.Head n} {T : Tm Tower.Head n} {i p d : Nat}
    (good : CtxFormed Core Γ) (overflow : i < storageFloor p d T) :
    ¬ Sized Core (sortAt i) p d Γ T := by
  intro sized
  exact Nat.not_lt_of_ge (storageFloor_le good (LevelTower.IsUniverse.sort _) sized) overflow

end Bounds

def annotateNames : {m n : Nat} → Names n → Ren m n → ATm Nat m → Option (ATm Tower.Head n)
  | _,_,_,ρ,.var i => some (.var (ρ i))
  | _,_,env,_,.const name => do return .ofTm (← resolve env name)
  | _,_,_,_,.head i => some (.head (sortAt i))
  | _,_,env,ρ,.pi a b => do
    return .pi (← annotateNames env ρ a) (← annotateNames (up env) (liftRen ρ) b)
  | _,_,env,ρ,.sigma a b => do
    return .sigma (← annotateNames env ρ a) (← annotateNames (up env) (liftRen ρ) b)
  | _,_,env,ρ,.id a x y => do
    return .id (← annotateNames env ρ a) (← annotateNames env ρ x) (← annotateNames env ρ y)
  | _,_,env,ρ,.lamBare t => do return .lamBare (← annotateNames (up env) (liftRen ρ) t)
  | _,_,env,ρ,.lamTyped a b => do
    return .lamTyped (← annotateNames env ρ a) (← annotateNames (up env) (liftRen ρ) b)
  | _,_,env,ρ,.app f a => do return .app (← annotateNames env ρ f) (← annotateNames env ρ a)
  | _,_,env,ρ,.pair a b => do return .pair (← annotateNames env ρ a) (← annotateNames env ρ b)
  | _,_,env,ρ,.fst x => do return .fst (← annotateNames env ρ x)
  | _,_,env,ρ,.snd x => do return .snd (← annotateNames env ρ x)
  | _,_,env,ρ,.refl x => do return .refl (← annotateNames env ρ x)

def readSource (s : Frame) (t : ATm Nat 0) : Option (ATm Tower.Head s.size) :=
  annotateNames s.names Fin.elim0 t

/-- Name resolution does not depend on first discarding written
domains. A domain can, however, mention a missing name. -/
theorem erase_resolution (env : Names n) (ρ : Ren m n) (a : ATm Nat m)
    {t : ATm Tower.Head n} (yes : annotateNames env ρ a = some t) :
    bindNames env ρ a.erase = some t.erase := by
  induction a generalizing n with
  | var | head => simp [annotateNames] at yes; subst t; rfl
  | const x =>
    simp [annotateNames,Option.bind_eq_some_iff] at yes
    obtain ⟨_,h,rfl⟩ := yes
    simp [ATm.erase,bindNames,h]
  | pi _ _ l r | sigma _ _ l r | app _ _ l r | pair _ _ l r =>
    simp [annotateNames, Option.bind_eq_some_iff] at yes
    obtain ⟨_,a,_,b,rfl⟩ := yes
    simp [ATm.erase,bindNames,l _ _ a,r _ _ b]
  | id _ _ _ l r s =>
    simp [annotateNames, Option.bind_eq_some_iff] at yes
    obtain ⟨_,a,_,b,_,c,rfl⟩ := yes
    simp [ATm.erase,bindNames,l _ _ a,r _ _ b,s _ _ c]
  | lamTyped _ _ _ ih =>
    simp [annotateNames, Option.bind_eq_some_iff] at yes
    obtain ⟨_,_,_,b,rfl⟩ := yes
    simp [ATm.erase,bindNames,ih _ _ b]
  | lamBare _ ih | fst _ ih | snd _ ih | refl _ ih =>
    simp [annotateNames, Option.bind_eq_some_iff] at yes
    obtain ⟨_,a,rfl⟩ := yes
    simp [ATm.erase,bindNames,ih _ _ a]

/-- Both transparent definitions and opaque theorems must provide
bodies. The interface reading uses no delta equation for either. -/
structure Binding where
  name : DeclName
  type : ATm Nat 0
  value : ATm Nat 0
  opaqueBody : Bool

inductive Issued (Q : Rules Tower.Head) (s : Frame) (b : Binding) : Frame → Prop where
  | intro {A value : ATm Tower.Head s.size} {u : Tower.Head} :
      resolve s.names b.name = none →
      readSource s b.type = some A → readSource s b.value = some value →
      ATyped Q s.context A (.head u) → Q.isUniverse u →
      ATyped Q s.context value A.erase → Issued Q s b (s.add b.name A.erase)

variable {b : Binding}

theorem Issued.extension (ok : Issued Q s b t) : Extension s t := by
  cases ok with
  | intro fresh _ _ _ _ _ => exact .add _ fresh _

theorem Issued.formed (ok : Issued Q s b t) (good : CtxFormed Q s.context) :
    CtxFormed Q t.context := by
  cases ok with
  | intro _ _ _ type hu _ => exact .snoc good ⟨_,hu,type.erase⟩

theorem Issued.declared (ok : Issued Q s b t) : Declared t b.name b.type.erase := by
  cases ok with
  | intro fresh written _ _ _ _ =>
    exact .add fresh (erase_resolution _ _ _ written)

def InhabitedAt (Q : Rules Tower.Head) (s : Frame) (T : Tm Nat 0) : Prop :=
  ∃ A, read s.names T = some A ∧ ∃ w, Typed Q s.context w A

/-- An old type cannot gain an inhabitant from a checked definition,
even when the proposed new witness refers to the added slot. Eliminate
the slot by substituting the checked body. -/
theorem Issued.conservative {T : Tm Nat 0} {A : Tm Tower.Head s.size}
    (ok : Issued Q s b t) (old : read s.names T = some A) :
    InhabitedAt Q t T ↔ InhabitedAt Q s T := by
  cases ok with
  | @intro B w _ fresh _ _ _ _ typed =>
    have next : read (s.add b.name B.erase).names T = some (rename wk A) :=
      read_rename (Keeps.extend fresh) T old
    constructor
    · rintro ⟨C,hC,p,hp⟩
      have e := Option.some.inj (hC.symm.trans next)
      subst C
      have used := Typed.instantiate (Γ := s.context) (A := B.erase) hp typed.erase
      rw [inst0_rename_wk] at used
      exact ⟨A,old,_,used⟩
    · rintro ⟨C,hC,p,hp⟩
      have e := Option.some.inj (hC.symm.trans old)
      subst C
      exact ⟨_,next,_,hp.weaken⟩

inductive Item where
  | family (d : Article)
  | definition (b : Binding)

def Step (Q : Rules Tower.Head) (s : Frame) : Item → Frame → Prop
  | .family d => Family Q s d
  | .definition v => Issued Q s v

theorem Step.extension {i : Item} (ok : Step Q s i t) : Extension s t := by
  cases i with
  | family => exact Family.extension ok
  | definition => exact Issued.extension ok

theorem Step.formed {i : Item} (levels : LevelModel Q Nat)
    (ok : Step Q s i t) (good : CtxFormed Q s.context) : CtxFormed Q t.context := by
  cases i with
  | family => exact Family.formed levels ok good
  | definition => exact Issued.formed ok good

/-- A library is ordered even though names are used for lookup. -/
inductive Library (Q : Rules Tower.Head) : Frame → List Item → Frame → Prop where
  | nil {s : Frame} : Library Q s [] s
  | cons {s t v : Frame} {d : Item} {ds : List Item} :
      Step Q s d t → Library Q t ds v → Library Q s (d :: ds) v

variable {ds : List Item} {i : Item}

theorem Library.extension (ok : Library Q s ds t) : Extension s t := by
  induction ok with
  | nil => exact Extension.start _
  | cons first _ ih => exact (Step.extension first).trans ih

theorem Library.formed (levels : LevelModel Q Nat) (ok : Library Q s ds t)
    (good : CtxFormed Q s.context) : CtxFormed Q t.context := by
  induction ok with
  | nil => exact good
  | cons first _ ih => exact ih (Step.formed levels first good)

theorem Library.atEntry (ok : Library Q s ds t) (inside : i ∈ ds) :
    ∃ before issued, Step Q before i issued ∧ Extension issued t := by
  induction ok with
  | nil => cases inside
  | cons first rest ih =>
    rcases List.mem_cons.mp inside with rfl | later
    · exact ⟨_,_,first,rest.extension⟩
    · exact ih later

theorem Library.append (first : Library Q s ds t) {rest : List Item}
    (second : Library Q t rest v) : Library Q s (ds ++ rest) v := by
  induction first with
  | nil => exact second
  | cons h _ ih => exact .cons h (ih second)

theorem Library.conservative {T : Tm Nat 0} {A : Tm Tower.Head s.size} {defs : List Binding}
    (ok : Library Q s (defs.map Item.definition) t) (old : read s.names T = some A) :
    InhabitedAt Q t T ↔ InhabitedAt Q s T := by
  induction defs generalizing s with
  | nil => cases ok; rfl
  | cons b rest ih =>
    cases ok with
    | cons h tail =>
      have step : Issued Q s b _ := h
      obtain ⟨_,_,names⟩ := step.extension
      exact (ih tail (read_rename names T old)).trans (step.conservative old)

/-- A query is checked in the resulting signature, without adding its
conclusion to that signature. -/
structure Claim where
  type : ATm Nat 0
  term : ATm Nat 0

def Supported (Q : Rules Tower.Head) (s : Frame) (claim : Claim) : Prop :=
  ∃ A term u, readSource s claim.type = some A ∧ readSource s claim.term = some term ∧
    ATyped Q s.context A (.head u) ∧ Q.isUniverse u ∧ ATyped Q s.context term A.erase

/-- A checked client still has its declared type on interpreting the
signature. The term in the theorem is the reading of the written
client, not a witness chosen by the author of the signature. -/
theorem Supported.realize {claim : Claim} {σ : Sub Tower.Head s.size m}
    {Γ : Ctx Tower.Head m} (proof : Supported Q s claim) (env : SubstMor Q s.context Γ σ) :
    ∃ a t, read s.names claim.type.erase = some a ∧ read s.names claim.term.erase = some t ∧
      IsType Q Γ (subst σ a) ∧ Typed Q Γ (subst σ t) (subst σ a) := by
  obtain ⟨A,w,u,typeRead,termRead,formed,hu,typed⟩ := proof
  exact ⟨_,_,erase_resolution _ _ _ typeRead,erase_resolution _ _ _ termRead,
    ⟨u,hu,formed.erase.substitute env⟩,typed.erase.substitute env⟩

end Mettapedia.Languages.MeTTa.Relay.SignatureFormation
