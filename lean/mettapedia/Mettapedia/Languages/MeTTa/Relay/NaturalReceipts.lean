module

public import Mettapedia.Languages.MeTTa.Relay.DependentArticles
meta import Mettapedia.Languages.MeTTa.Relay.DependentArticles

/-!
# Replay of closed computational witnesses

The receiver has no submission-dependent axioms. The operational
meaning of a natural term is specified by indexed evaluation, including
an arithmetic interpretation of all the supported lambda bodies.
The article instead checks applications by explicit substitution.
The two ways of understanding an application must agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.NaturalReceipts

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.GSLT.LanguageDef InferenceChecker InferenceLanguageWire

abbrev P := Pattern

def num : P := .apply "Nat" []
def zero : P := .apply "zero" []
def next (x : P) : P := .apply "succ" [x]
def lam (b : P) : P := .apply "Lam" [num,.lambda none b]
def app (f x : P) : P := .apply "App" [f,x]
def proj (s : String) (x y : P) : P := .apply s [.apply "Pair" [x,y]]
def lit (x : P) : P := .apply "Unquote" [.apply "quote" [x]]
def staged (f x : P) : P :=
  .apply "Unquote" [.apply "CodeApp" [.apply "quote" [f], .apply "quote" [x]]]
def reflAt (x : P) : P := .apply "Refl" [x]
def eqAt (x y : P) : P := .apply "Id" [num,x,y]

def numeral : ℕ → P
  | 0 => zero
  | n+1 => next (numeral n)

def offset : ℕ → P
  | 0 => .bvar 0
  | n+1 => next (offset n)

theorem substitute (x k : ℕ) :
    instantiateBVar (numeral x) (offset k) = numeral (x + k) := by
  induction k with
  | zero =>
    simp [offset, instantiateBVar, instantiateBVarAt, liftBVars_zero]
  | succ k ih =>
    simp only [offset, numeral, next, instantiateBVar, instantiateBVarAt,
      List.map_cons, List.map_nil] at ih ⊢
    rw [ih]
    rfl

inductive Evaluates : P → ℕ → Prop where
  | nil : Evaluates zero 0
  | succ {x n} : Evaluates x n → Evaluates (next x) (n+1)
  | act {x n} (k : ℕ) : Evaluates x n → Evaluates (app (lam (offset k)) x) (n+k)
  | fst {x y m n} : Evaluates x m → Evaluates y n → Evaluates (proj "Fst" x y) m
  | snd {x y m n} : Evaluates x m → Evaluates y n → Evaluates (proj "Snd" x y) n
  | force {x n} : Evaluates x n → Evaluates (lit x) n
  | applyCode {f x n} : Evaluates (app f x) n → Evaluates (staged f x) n

theorem numeral_injective : Function.Injective numeral := by
  intro m
  induction m with
  | zero => intro n h; cases n <;> simp [numeral, next, zero] at h ⊢
  | succ m ih =>
    intro n h
    cases n with
    | zero => simp [numeral, next, zero] at h
    | succ n => exact congrArg Nat.succ (ih (by simpa [numeral,next] using h))

theorem offset_injective : Function.Injective offset := by
  intro m
  induction m with
  | zero => intro n h; cases n <;> simp [offset,next] at h ⊢
  | succ m ih =>
    intro n h
    cases n with
    | zero => simp [offset,next] at h
    | succ n => exact congrArg Nat.succ (ih (by simpa [offset,next] using h))

theorem Evaluates.unique {x : P} {m n} (a : Evaluates x m) (b : Evaluates x n) : m = n := by
  generalize h : x = y at b
  induction a generalizing y n <;> cases b <;>
    simp [app, lam, next, proj, zero, lit, staged, offset_injective.eq_iff] at h <;>
    grind [app]

def runs (x v : P) : P := .apply "Runs" [x,v]
def acts (x : P) : P := .apply "Acts" [x]
def has (x t : P) : P := .apply "Has" [x,t]

def Means : P → Prop
  | .apply "Runs" [x,v] => ∃ n, Evaluates x n ∧ v = numeral n
  | .apply "Acts" [f] => ∃ n, f = lam (offset n)
  | .apply "Has" [x,t] =>
    (t = num ∧ ∃ n, Evaluates x n) ∨
    ∃ a b y n, t = eqAt a b ∧ x = reflAt y ∧
        Evaluates a n ∧ Evaluates b n ∧ Evaluates y n
  | _ => False

def zeroV : RuleSchema where
  id := ⟨"zeroV"⟩
  metavariables := []
  premises := []
  conclusion := runs zero zero

def succV : RuleSchema where
  id := ⟨"succV"⟩
  metavariables := [("x",0),("n",0)]
  premises := [runs (.fvar "x") (.fvar "n")]
  conclusion := runs (next (.fvar "x")) (next (.fvar "n"))

def identityF : RuleSchema where
  id := ⟨"identityF"⟩
  metavariables := []
  premises := []
  conclusion := acts (lam (.bvar 0))

def succF : RuleSchema where
  id := ⟨"succF"⟩
  metavariables := [("b",1)]
  premises := [acts (lam (.fvar "b"))]
  conclusion := acts (lam (next (.fvar "b")))

def applyV : RuleSchema where
  id := ⟨"applyV"⟩
  metavariables := [("b",1),("a",0),("m",0),("o",0),("n",0)]
  premises := [acts (lam (.fvar "b")), runs (.fvar "a") (.fvar "m"), runs (.fvar "o") (.fvar "n")]
  conclusion := runs (app (lam (.fvar "b")) (.fvar "a")) (.fvar "n")
  sideConditions := [.explicitSubstitution 0 0 2 3]

def projection (name head value : String) : RuleSchema where
  id := ⟨name⟩
  metavariables := [("x",0),("y",0),("m",0),("n",0)]
  premises := [runs (.fvar "x") (.fvar "m"), runs (.fvar "y") (.fvar "n")]
  conclusion := runs (proj head (.fvar "x") (.fvar "y")) (.fvar value)

def literalV : RuleSchema where
  id := ⟨"literalV"⟩
  metavariables := [("a",0),("n",0)]
  premises := [runs (.fvar "a") (.fvar "n")]
  conclusion := runs (lit (.fvar "a")) (.fvar "n")

def stagedV : RuleSchema where
  id := ⟨"stagedV"⟩
  metavariables := [("f",0),("a",0),("n",0)]
  premises := [runs (app (.fvar "f") (.fvar "a")) (.fvar "n")]
  conclusion := runs (staged (.fvar "f") (.fvar "a")) (.fvar "n")

def naturalT : RuleSchema where
  id := ⟨"naturalT"⟩
  metavariables := [("x",0),("n",0)]
  premises := [runs (.fvar "x") (.fvar "n")]
  conclusion := has (.fvar "x") num

def reflT : RuleSchema where
  id := ⟨"reflT"⟩
  metavariables := [("x",0),("a",0),("b",0),("n",0)]
  premises := [runs (.fvar "x") (.fvar "n"), runs (.fvar "a") (.fvar "n"),
               runs (.fvar "b") (.fvar "n")]
  conclusion := has (reflAt (.fvar "x")) (eqAt (.fvar "a") (.fvar "b"))

open DependentArticles.Example (ctor)

def definition : CalculusLanguageDef where
  name := "NaturalReceipts"
  types := [TypeDecl.plain "Term"]
  terms := [ctor "Nat" 0, ctor "zero" 0, ctor "succ" 1, ctor "Lam" 2, ctor "App" 2,
    ctor "Id" 3, ctor "Refl" 1, ctor "Pair" 2, ctor "Fst" 1, ctor "Snd" 1,
    ctor "quote" 1, ctor "CodeApp" 2, ctor "Unquote" 1]
  equations := []
  rewrites := []
  judgments := [⟨"Runs",2⟩,⟨"Acts",1⟩,⟨"Has",2⟩]
  rules := [zeroV,succV,identityF,succF,applyV,projection "fstV" "Fst" "m",
    projection "sndV" "Snd" "n",literalV,stagedV,naturalT,reflT]

theorem numeral_value (n : ℕ) : Evaluates (numeral n) n := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .succ ih

theorem application {body a m o n : P}
    (map : Means (acts (lam body))) (arg : Means (runs a m))
    (result : Means (runs o n)) (substitution : instantiateBVar m body = o) :
    Means (runs (app (lam body) a) n) := by
  simp only [acts, runs, Means] at map arg result ⊢
  obtain ⟨k,same⟩ := map
  simp [lam] at same
  obtain ⟨x,ev,rfl⟩ := arg
  obtain ⟨y,out,rfl⟩ := result
  rw [← substitution, same, substitute] at out
  have eq := out.unique (numeral_value _)
  subst y
  subst body
  exact ⟨x+k,.act k ev,rfl⟩

theorem reflection {x a b n : P} (t : Means (runs x n)) (l : Means (runs a n))
    (r : Means (runs b n)) : Means (has (reflAt x) (eqAt a b)) := by
  simp only [runs, has, Means] at t l r ⊢
  obtain ⟨i,tx,rfl⟩ := t
  obtain ⟨j,ta,e⟩ := l
  obtain ⟨k,tb,f⟩ := r
  obtain rfl := numeral_injective e
  obtain rfl := numeral_injective f
  exact Or.inr ⟨a,b,x,_,rfl,rfl,ta,tb,tx⟩

private theorem lifted {b : P} (t : Means (acts (lam b))) :
    Means (acts (lam (next b))) := by
  simp only [acts, Means] at t ⊢
  obtain ⟨n,h⟩ := t
  simp [lam] at h
  exact ⟨n+1,by rw [h]; rfl⟩

set_option maxHeartbeats 1500000 in
theorem node_sound (valid : definition.isValid = true)
    (r : RuleInstance) (ps : List P) (g : P)
    (used : RuleApplication ⟨definition,valid⟩ r ps g) (ih : ∀ p ∈ ps, Means p) :
    Means g := by
  obtain ⟨name,args⟩ := r
  cases used with
  | intro rule lookup argsValid side pre out =>
    have mem := List.mem_of_find?_eq_some lookup
    have goal := instantiateSchemaAt?_eq_some_iff_instantiates.mpr out
    have premises := instantiateSchemasAt?_complete pre
    have len : args.length = rule.metavariables.length := (argumentsValidAt_length argsValid).symm
    simp only [definition, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [zeroV, succV, identityF, succF, applyV, projection, literalV, stagedV,
        naturalT, reflT, List.length_cons, List.length_nil] at len
      revert len
      repeat' (intro h; obtain ⟨_,_,rfl,rest⟩ := List.length_eq_succ_iff.mp h; revert rest)
      intro empty
      cases List.length_eq_zero_iff.mp empty
      simp [zeroV,succV,identityF,succF,applyV,projection,literalV,stagedV,naturalT,reflT,
        RuleSchema.sideConditionsHold, instantiateSchemaAt?, instantiateSchemasAt?,
        lookupArgumentAt?, has, runs, acts, app, next, lam, num, zero, eqAt, reflAt, proj, lit,
        staged] at premises goal side
      subst ps g
    · exact ⟨0,.nil,rfl⟩
    · obtain ⟨k,e,rfl⟩ := ih _ (List.mem_cons_self ..)
      exact ⟨k+1,.succ e,rfl⟩
    · exact ⟨0,rfl⟩
    · exact lifted (ih _ (List.mem_cons_self ..))
    · exact application (ih _ (List.mem_cons_self ..))
        (ih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) side
    · obtain ⟨m,e,rfl⟩ := ih _ (List.mem_cons_self ..)
      obtain ⟨_,f,_⟩ := ih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ⟨m,.fst e f,rfl⟩
    · obtain ⟨_,e,_⟩ := ih _ (List.mem_cons_self ..)
      obtain ⟨n,f,rfl⟩ := ih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      exact ⟨n,.snd e f,rfl⟩
    · obtain ⟨n,e,rfl⟩ := ih _ (List.mem_cons_self ..)
      exact ⟨n,.force e,rfl⟩
    · obtain ⟨n,e,rfl⟩ := ih _ (List.mem_cons_self ..)
      exact ⟨n,.applyCode e,rfl⟩
    · obtain ⟨n,e,_⟩ := ih _ (List.mem_cons_self ..)
      exact Or.inl ⟨rfl,n,e⟩
    · exact reflection (ih _ (List.mem_cons_self ..))
        (ih _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (ih _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-- No user-supplied rule can extend this replayer. -/
def certify (g : Pattern) (p : RawProof) : Bool :=
  definition.isValid && (RuntimeInferenceLanguage.ofDefinition definition).checkRaw g p

theorem sound {g : P} {p : RawProof} (accepted : certify g p = true) : Means g := by
  obtain ⟨valid,yes⟩ := Bool.and_eq_true_iff.mp accepted
  have generic := RuntimeInferenceLanguage.checkRaw_sound ⟨definition,valid⟩ g p yes
  obtain ⟨tree⟩ := checkRaw_soundness generic
  exact Derivation.sound_of_ruleApplications Means (node_sound valid) tree

theorem endpoints {x a b : P} {p : RawProof}
    (ok : certify (has (reflAt x) (eqAt a b)) p = true) :
    ∃ n, Evaluates x n ∧ Evaluates a n ∧ Evaluates b n := by
  have h := sound ok
  simp [has,Means,eqAt,num,reflAt] at h
  grind

theorem different_counts (p : RawProof) :
    certify (has (reflAt zero) (eqAt zero (next zero))) p = false := by
  by_contra h
  obtain ⟨n,hx,_,hb⟩ := endpoints (Bool.eq_true_of_not_eq_false h)
  have := hx.unique .nil
  have := hb.unique (.succ .nil)
  omega

def exampleProof : RawProof :=
  let z := RawProof.node ⟨⟨"zeroV"⟩,[]⟩ []
  let q := RawProof.node ⟨⟨"literalV"⟩,[zero,zero]⟩ [z]
  let d := RawProof.node ⟨⟨"sndV"⟩,[zero,zero,zero,zero]⟩ [z,z]
  .node ⟨⟨"reflT"⟩,[zero,lit zero,proj "Snd" zero zero,zero]⟩ [z,q,d]

def exampleGoal : P := has (reflAt zero) (eqAt (lit zero) (proj "Snd" zero zero))

#guard certify exampleGoal exampleProof
#guard !certify (has (reflAt zero) (eqAt zero (next zero))) exampleProof

end Mettapedia.Languages.MeTTa.Relay.NaturalReceipts
