module

public import Mettapedia.Validation.MeTTa.Relay.MaterialSignature
public import Mettapedia.Languages.MeTTa.Relay.ConstructorTyping
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyGround
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionBudget

/-!
# Reading constructor proofs at computed natural indices

A successful read retains the supplied constructor word and its
indices. Each child is checked against the parameter and argument
context at that occurrence. The result is a statement about one
word, not a decision procedure for inhabitation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.MeTTa.Relay.MaterialWitness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Declaration.IndexedFamily IndexedSource Ground
open ProductRecursion (Meter)
open Mettapedia.Languages.MeTTa.Relay

variable {n count : Nat} {Γ : Context 0 n} {axes : List (Axis 0)}
    {roles : Roles 0}

def readIndex (e : Env Γ) : Index Γ → Meter ℕ
  | .zero => pure 0
  | .localNat a => pure (a.atEnv e)
  | .succ x => do return (← readIndex e x) + 1
  | .compute f x => do
    let i ← readIndex e x
    ProductRecursion.run f (fun _ => i)

theorem index_exact (e : Env Γ) (x : Index Γ) :
    Meter.Settles (readIndex e x) (x.atEnv e) := by
  induction x with
  | zero | localNat => exact Meter.Settles.pure _
  | succ x h =>
    rw [readIndex,Index.atEnv]
    apply h.bind
    exact Meter.Settles.pure _
  | compute f x h =>
    rw [readIndex,Index.atEnv]
    apply h.bind
    exact ProductRecursion.run_exact f _

def values (e : Env Γ) : {as : List (Axis 0)} → Target Γ as → Meter (List ℕ)
  | [],.done => pure []
  | .number::_,.next x xs => do return (← readIndex e x) :: (← values e xs)
  | .item i::_,_ | .sequence i::_,_ => i.elim0

theorem values_exact {b : Base.{0} 0} (e : Values b Γ) (t : Target Γ axes) :
    Meter.Settles (values (numbers e) t) (vector b (t.run e)) := by
  induction t with
  | done => exact Meter.Settles.pure _
  | @next a as x xs ih =>
    cases a with
    | item i | sequence i => exact i.elim0
    | number =>
      change Index Γ at x
      simp only [vector]
      apply (index_exact _ x).bind
      apply ih.bind
      exact Meter.Settles.pure _

variable (d : Rows roles axes count) (label : Fin count → DeclName)

def Explains (t : Raw) (answer : List ℕ) :=
  ∀ b : Base.{0} 0, ∃ i : Indices b axes,
    vector b i = answer ∧ ∃ w : Witness b d i, w.term label = t

def Accounts (r : Row axes Γ) (env : Env Γ) (args : List Raw) (answer : List ℕ) :=
  ∀ (b : Base.{0} 0) (e : Values b Γ), numbers e = env →
    ∃ i : Indices b axes, vector b i = answer ∧ ∃ v : Supply b d r e i, v.terms label = args

structure Report (P : List ℕ → Prop) where
  result : List ℕ
  remaining : ℕ
  ok : P result

inductive Stop where
  | outside
  | clock
  | mismatch
  deriving DecidableEq, Repr

def digits : (t : Raw) → Option {k : ℕ // ProductRecursion.numeral k = t}
  | .const `zero => some ⟨0,rfl⟩
  | .app (.const `succ) t => do
    let i ← digits t
    return ⟨i.val+1,by rw [ProductRecursion.numeral,i.property]⟩
  | _ => none

def ReadChild :=
  ∀ (t : Raw), ℕ → Except Stop (Report (Explains d label t))

def gather (child : ReadChild d label) :
    {n : ℕ} → {Γ : Context 0 n} → (r : Row axes Γ) → (env : Env Γ) →
      (xs : List Raw) → ℕ → Except Stop (Report (Accounts d label r env xs))
  | _,_,.endAt target,env,[],fuel =>
    match done : (values env target).run fuel with
    | none => .error .clock
    | some (answer,left) => .ok ⟨answer,left,by
        intro b e h
        rw [← h] at done
        exact ⟨_,((values_exact e target).result done).1.symm,.finish target,rfl⟩⟩
  | _,_,.bind (u := kind) arg r,env,x::xs,fuel =>
    match kind, arg with
    | _,.plain dom =>
      match dom with
      | .nat => do
        let some v := digits x | throw .outside
        let tail ← gather child r (extend (k := .number) env v.val) xs fuel
        return ⟨tail.result,tail.remaining,by
          intro b e h
          obtain ⟨i,eq,w,quoted⟩ :=
            tail.ok b (extendValues (k := .number) e ⟨v.val⟩) (by subst env; exact numbers_extend (k := .number) e ⟨v.val⟩)
          exact ⟨i,eq,.number v.val w,congrArg₂ List.cons v.property quoted⟩⟩
      | _ => .error .outside
    | _,.recursive t => do
      let actual ← child x fuel
      match done : (values env t).run actual.remaining with
      | none => throw .clock
      | some (needed,left) =>
        if agree : actual.result = needed then
          let tail ← gather child r (extend (k := .other) env PUnit.unit) xs left
          return ⟨tail.result,tail.remaining,by
            intro b e h
            obtain ⟨u,hu,w,here⟩ := actual.ok b
            rw [← h] at done
            have same : u = t.run e := vector_injective b
              ((hu.trans agree).trans ((values_exact e t).result done).1)
            subst u
            obtain ⟨i,eq,v,quoted⟩ :=
              tail.ok b (extendValues (k := .other) e PUnit.unit) (by subst env; exact numbers_extend (k := .other) e PUnit.unit)
            exact ⟨i,eq,.child w v,congrArg₂ List.cons here quoted⟩⟩
        else throw .mismatch
    | _,_ => .error .outside
  | _,_,_,_,_,_ => .error .outside

def locate (t : Raw) :
    Option {p : Fin count × List Raw // applyArgs (.const (label p.1)) p.2 = t} :=
  (List.finRange count).findSome? fun tag => do
    let xs ← Paths.spine (label tag) t []
    if ok : applyArgs (.const (label tag)) xs = t then return ⟨(tag,xs),ok⟩
    else none

/-- The first budget bounds descent in the supplied constructor
syntax. Arithmetic visits are charged separately across all branches. -/
def inspect : ℕ → ReadChild d label
  | 0 => fun _ _ => .error .clock
  | depth+1 => fun t fuel => do
    let some hit := locate label t | throw .outside
    let initial : Env roles.context := fun i => i.elim0
    let v ← gather d label (inspect depth) (d hit.val.1) initial hit.val.2 fuel
    return ⟨v.result,v.remaining,by
      intro b
      have empty : numbers (available roles b) = initial := by funext i; exact i.elim0
      obtain ⟨i,key,w,spells⟩ := v.ok b _ empty
      refine ⟨i,key,Witness.cite hit.val.1 w,?_⟩
      rw [Witness.term,spells]
      exact hit.property⟩

theorem member {t : Raw} {keys : List ℕ} (h : Explains d label t keys) (b : Base.{0} 0) :
    ∃ (i : Indices b axes) (w : Witness b d i),
      vector b i = keys ∧ w.term label = t ∧ w.member ∈ (Rows.carrier d b i).carrier ∧
        ∀ v : Witness b d i, v.member = w.member → v.term label = t := by
  obtain ⟨i,e,w,h⟩ := h b
  exact ⟨i,w,e,h,(w.at_index i).mpr rfl,fun v eq => (v.keeps_term _ label eq).trans h⟩

def tuple : (xs : List Raw) →
    Option {ks : List ℕ // ks.map ProductRecursion.numeral = xs}
  | [] => some ⟨[],rfl⟩
  | x::xs => do
    let i ← digits x
    let tail ← tuple xs
    return ⟨i.val::tail.val,congrArg₂ List.cons i.property tail.property⟩

/-- A positive answer names both the family application and the
constructor word. Equal material witnesses at the requested indices
read back to the same word. -/
def At (family : DeclName) (t T : Raw) : Prop :=
  ∀ b : Base.{0} 0, ∃ (i : Indices b axes) (w : Witness b d i),
    applyArgs (.const family) ((vector b i).map ProductRecursion.numeral) = T ∧
    w.term label = t ∧ w.member ∈ (Rows.carrier d b i).carrier ∧
      ∀ v : Witness b d i, v.member = w.member → v.term label = t

def check (family : DeclName) (depth visits : ℕ) (t T : Raw) :
    Except Stop (PLift (At d label family t T)) := do
  match h : Paths.spine family T [] with
  | none => throw .outside
  | some xs =>
    let some asked := tuple xs | throw .outside
    let r ← inspect d label depth t visits
    if e : r.result = asked.val then
      return ⟨by
        intro b
        obtain ⟨i,w,keys,tail⟩ := member d label r.ok b
        refine ⟨i,w,?_,tail⟩
        rw [keys,e,asked.property]
        exact Paths.spine_sound family h⟩
    else throw .mismatch

open InductionArticle (Article)

def Meaning : (a : Article) → MaterialFormation.Compiled a → Raw → Raw → Prop
  | ⟨name,0,_,cs⟩,c => At c.rows (fun tag => cs[tag].label) name
  | ⟨_,_+1,_,_⟩,_ => fun _ _ => False

/-- The height of the application tree covers all constructor
children. No independent proof-depth bound from the caller. -/
def height : Raw → ℕ
  | .app f x => max (height f) (height x) + 1
  | _ => 1

def verify (visits : ℕ) (t T : Raw) :
    (a : Article) → (c : MaterialFormation.Compiled a) →
      Except Stop (PLift (Meaning a c t T))
  | ⟨name,0,_,cs⟩,c => check c.rows (fun tag => cs[tag].label) name (height t) visits t T
  | ⟨_,_+1,_,_⟩,_ => .error .outside

/-- Only use the rows and labels obtained from the checked signature,
never a separately supplied model or decoding table. -/
def review {config prior defs a space} (r : MaterialSignature.Receipt config prior defs a space)
    (visits : ℕ) (t T : Raw) :
    Except Stop (PLift (Meaning (IndexExpansion.openArticle a defs) r.reading t T)) :=
  verify visits t T _ r.reading

open SignatureFormation (Frame)
open TypedEquality TypedEquality.Normalization

theorem typed {a : Article} {ls : NumbersWithIdentity.Levels} {s v : Frame}
    (c : MaterialFormation.Compiled a)
    (start : CtxFormed (NumbersWithIdentity.rules ls) s.context)
    (formed : SignatureFormation.Family (NumbersWithIdentity.rules ls) s a v)
    {t T : Raw} (h : Meaning a c t T) :
    ConstructorTyping.Judgment ls v t T := by
  cases a with | mk name count kind cs =>
    cases count with
    | succ => exact False.elim h
    | zero =>
      let base : Base.{0} 0 := .plain Fin.elim0 Catalogue.finite
      obtain ⟨i,w,eq,word,_,_⟩ := h base
      subst t
      subst T
      exact ConstructorTyping.in_signature start formed c w

/-- Replay the original expression in the context erected from this
very signature, with transparent bodies instantiated. No arbitrary
interpretation supplying the constructors is required. -/
theorem accepted {config prior defs a space} (r : MaterialSignature.Receipt config prior defs a space)
    {visits : ℕ} {t T : Raw} (positive : (review r visits t T).isOk = true) :
    Meaning (IndexExpansion.openArticle a defs) r.reading t T ∧
    ∃ (env : SignatureFormation.Names r.interpretation.size) (result : Frame),
      SignatureFormation.Family (NumbersWithIdentity.rules config.levels)
        ⟨r.interpretation.size,r.interpretation.target,env⟩
        (IndexExpansion.openArticle a defs) result ∧
      CtxFormed (NumbersWithIdentity.rules config.levels) result.context ∧
      ConstructorTyping.Judgment config.levels result t T := by
  obtain ⟨env,result,good,formed⟩ := IndexExpansion.formation
    (r.basis.formed config) r.derived r.formed r.reading.source.1
  cases eq : review r visits t T with
  | error _ => rw [eq] at positive; contradiction
  | ok claim =>
    have start : CtxFormed (NumbersWithIdentity.rules config.levels)
        (⟨r.interpretation.size,r.interpretation.target,env⟩ : Frame).context := good
    exact ⟨claim.down,env,result,formed,
      formed.formed (NumbersWithIdentity.setting config.levels).levels start,
      typed r.reading start formed claim.down⟩

end Mettapedia.Validation.MeTTa.Relay.MaterialWitness
