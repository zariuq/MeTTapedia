module

public import Mettapedia.Logic.TierZero.Certification.Reconstruction
public import Mettapedia.GSLT.Compilation.Correctness.TelescopeCalls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands

/-!
# Argument reconstruction as a GSLT judgment

The graph traversal is a judgment over states. Its native data parameters
are a presentation, its matcher, open hypotheses and a root query. In
particular, judgments are never converted to strings or first-order codes.
The reader runs at elaboration. The kernel checks the resulting signature,
the ordered inferences and their interpretation as Transform calls.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.ReconstructionSource

open ProofReconstruction
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.GSLT.Compilation.Correctness

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
#judgment_module_file "../../../../../../metta/gslt/module/ProofReconstruction.module"
end

def S : TypeExpr := .base "State"
def decls : List Declaration := [⟨"accepts",[S],[],.ordinary⟩]
def call (p : Pattern) : Call := ⟨"accepts",[p]⟩
def unary (f : String) : Pattern := .apply f [.fvar "s"]
def nextRule (n f : String) : Inference :=
  ⟨n,[("s",S)],[.call (call (unary f))],call (.fvar "s")⟩
def finishRule : Inference := ⟨"Finish",[("s",S)],[],call (unary "finished")⟩
def rules := [nextRule "Read" "readChildren",nextRule "Match" "matchArguments",
  nextRule "Apply" "applyRule",finishRule]

def constructor (n : String) : GrammarRule :=
  { label := n, category := "State", params := [.simple "s" S],
    syntaxPattern := [.terminal n,.nonTerminal "s"] }

def read? (m : ModuleData) (bs : List (String × Blocks)) : Option (List Inference) := do
  let ⟨[], "ProofReconstruction", [⟨"Reconstruction", [],
    .extend (some (.extend none [])) [.types ts, .terms cs []]⟩],
    some (["Reconstruction"], [])⟩ := m | none
  let [("Reconstruction",⟨ds,[],rs⟩)] := bs | none
  guard (ts = [⟨"State",.ast⟩] ∧ ds = decls ∧
    cs = ["readChildren","matchArguments","applyRule","finished"].map constructor)
  return rs

def source := read? ProofReconstruction.module ProofReconstruction.judgments

theorem source_read : source = some rules := by decide +kernel

variable {P : Presentation.{0}} [DecidableEq P.J]

/-- A phase remembers all ordered citations, including repeated uses. -/
inductive State (P : Presentation.{0}) where
  | walk (done : List P.J) (pending : List (ImplicitNode P))
  | children (done : List P.J) (r : P.R) (kids : List Kid) (rest : List (ImplicitNode P))
      (js : List P.J)
  | arguments (done : List P.J) (r : P.R) (kids : List Kid) (rest : List (ImplicitNode P))
      (a : P.A)

structure Query (P : Presentation.{0}) where
  matcher : Matcher P
  hyps : List P.J
  root : Kid
  goal : P.J

variable (q : Query P)

def readChildren : State P → Option (State P)
  | .walk done ((r,kids)::rest) =>
      (kids.mapM (lookup q.hyps done)).map (.children done r kids rest)
  | _ => none

def matchArguments : State P → Option (State P)
  | .children done r kids rest js => (q.matcher.solve r js).map (.arguments done r kids rest)
  | _ => none

def applyRule : State P → Option (State P)
  | .arguments done r kids rest a => do
    let (ps,c) ← P.inst r a
    guard (discharge (lookup q.hyps done) ps kids)
    return .walk (done ++ [c]) rest
  | _ => none

def finished : State P → Option (State P)
  | .walk done [] => if lookup q.hyps done q.root = some q.goal then some (.walk done []) else none
  | _ => none

def operation : String → State P → Option (State P)
  | "readChildren" => readChildren q
  | "matchArguments" => matchArguments q
  | "applyRule" => applyRule q
  | "finished" => finished q
  | _ => fun _ => none

def arg (a : Assign (State P)) : Option (State P) :=
  match a "s" with
  | some (0,x) => some x
  | _ => none

def readState (a : Assign (State P)) : Pattern → Option (State P)
  | .fvar "s" => arg a
  | .apply f [.fvar "s"] => (arg a).bind (operation q f)
  | _ => none

/-- All object-language scopes belong to P.J and P.A. No inference in
the traversal extends the scope of an object-language variable. -/
def model : Model where
  Val := State P
  ren _ x := x
  ren_id _ := rfl
  ren_comp _ _ _ := rfl
  read _ _ a p := readState q a p
  read_ren _ _ a p f := by
    have e : a.ren (fun _ x => x) f = a := by
      funext x
      simp only [Assign.ren]
      cases a x <;> rfl
    rw [e]
    cases readState q a p <;> rfl
  holds _ _ _ _ _ := False
  holds_ren _ _ _ _ _ _ h := h

abbrev J := Judgment (model q) decls
def atState (s : State P) : J q := (⟨0,by decide⟩,[s])
abbrev Goal := Sequent (judgments (model q) decls)
def query (s : State P) : Goal q := ⟨(0 : Nat),[],atState q s⟩
abbrev theory := Meaning.signature (model q) decls rules
abbrev Derives (j : Goal q) := Mettapedia.TypeTheory.JudgmentDerivation.Derivation ((theory q).signature weakening.wk) j

def readJ (v : Option (State P)) := v.map (atState q)

theorem read_formal (a : Assign (State P)) :
    readCall (model q) decls [] a (call (.fvar "s")) = readJ q (arg a) := by
  change ((arg a).bind fun v => some (v :: [])).map _ = _
  cases arg a <;> rfl

theorem read_unary (a : Assign (State P)) (f : String) :
    readCall (model q) decls [] a (call (unary f)) = readJ q ((arg a).bind (operation q f)) := by
  change (((arg a).bind (operation q f)).bind fun v => some (v :: [])).map _ = _
  cases (arg a).bind (operation q f) <;> rfl

/-- Recognition of the remaining suffix from a walk state. -/
def accepts (done : List P.J) (rest : List (ImplicitNode P)) : Prop :=
  ∃ final, replayImplicit q.matcher q.hyps done rest = some final ∧
    lookup q.hyps final q.root = some q.goal

def committed : State P → Prop
  | .walk done rest => accepts q done rest
  | _ => False

def applied (s : State P) : Prop := ∃ t, applyRule q s = some t ∧ committed q t
def solved (s : State P) : Prop := ∃ t, matchArguments q s = some t ∧ applied q t

def valid : State P → Prop
  | .walk done rest => accepts q done rest
  | .arguments d r k l a => applied q (.arguments d r k l a)
  | .children d r k l js => solved q (.children d r k l js)

theorem step (d : List P.J) (r : P.R) (kids : List Kid) (rest : List (ImplicitNode P)) :
    accepts q d ((r,kids)::rest) ↔
      ∃ s, readChildren q (.walk d ((r,kids)::rest)) = some s ∧ solved q s := by
  unfold accepts
  rw [replayImplicit.eq_def,readChildren]
  cases h : kids.mapM (lookup q.hyps d) with
  | none => simp [h]
  | some js =>
    simp only [h,Option.map_some,Option.some.injEq,exists_eq_left']
    unfold solved
    rw [matchArguments]
    cases ha : q.matcher.solve r js with
    | none => simp
    | some a =>
      simp only [Option.map_some,Option.some.injEq,exists_eq_left']
      unfold applied
      rw [applyRule]
      cases hi : P.inst r a with
      | none => simp
      | some x =>
        obtain ⟨ps,c⟩ := x
        cases hd : discharge (lookup q.hyps d) ps kids <;>
          simp [hd,committed,accepts,guard]

theorem read_valid (s t : State P) (h : readChildren q s = some t) (v : valid q t) :
    valid q s := by
  match s with
  | .walk d ((r,kids)::rest) =>
    apply (step q d r kids rest).mpr
    rw [readChildren] at h
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_,by rw [readChildren]; exact Option.map_eq_some_iff.mpr ⟨_,by assumption,rfl⟩,v⟩
  | .walk _ [] | .children .. | .arguments .. => contradiction

theorem solve_valid (s t : State P) (h : matchArguments q s = some t) (v : valid q t) :
    valid q s := by
  cases s with
  | children d r kids rest js =>
    refine ⟨t,h,?_⟩
    rw [matchArguments] at h
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    exact v
  | _ => contradiction

theorem apply_valid (s t : State P) (h : applyRule q s = some t) (v : valid q t) :
    valid q s := by
  cases s with
  | arguments d r kids rest a =>
    refine ⟨t,h,?_⟩
    rw [applyRule] at h
    cases hi : P.inst r a with
    | none => simp [hi] at h
    | some x =>
      obtain ⟨ps,c⟩ := x
      cases hd : discharge (lookup q.hyps d) ps kids <;> simp [hi,hd,guard] at h
      subst t
      exact v
  | _ => contradiction

theorem finish_valid (s t : State P) (h : finished q s = some t) : valid q t := by
  match s with
  | .walk d [] =>
    rw [finished] at h
    split at h
    · cases h
      exact ⟨d,rfl,by assumption⟩
    · contradiction
  | .walk _ (_::_) | .children .. | .arguments .. => contradiction

def good (j : J q) := ∃ s, j = atState q s ∧ valid q s

theorem next_sound {j k : J q} (n f : String)
    (inv : ∀ s t, operation q f s = some t → valid q t → valid q s)
    (i : Instance (model q) decls (nextRule n f) j)
    (child : readCall (model q) decls [] i.assign (call (unary f)) = some k)
    (ok : good q k) : good q j := by
  have hc : readCall (model q) decls [] i.assign (call (.fvar "s")) = some j := i.concl
  erw [read_formal q i.assign,readJ,Option.map_eq_some_iff] at hc
  obtain ⟨s,hs,rfl⟩ := hc
  obtain ⟨t,rfl,ht⟩ := ok
  erw [read_unary q i.assign f,readJ,hs,Option.bind_some,Option.map_eq_some_iff] at child
  obtain ⟨u,hu,eq⟩ := child
  have : u = t := (List.cons.inj (congrArg Prod.snd eq)).1
  subst u
  exact ⟨s,rfl,inv _ _ hu ht⟩

theorem finish_sound {j : J q} (i : Instance (model q) decls finishRule j) : good q j := by
  have hc : readCall (model q) decls [] i.assign (call (unary "finished")) = some j := i.concl
  erw [read_unary q i.assign "finished",readJ,Option.map_eq_some_iff] at hc
  obtain ⟨t,h,rfl⟩ := hc
  obtain ⟨s,_,hs⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨t,rfl,finish_valid q s t hs⟩

abbrev sig := (theory q).signature weakening.wk

theorem child_read {p : Goal q} (o : Fin rules.length)
    (i : Instance (model q) decls rules[o] p.concl)
    (s : Fin (slots rules[o]).length) :
    readCall (model q) decls (names (slots rules[o])[s].scope) i.assign
      (slots rules[o])[s].call =
      some ((sig q).hypothesis (judgment := p) (.inr ⟨o,i⟩) s).concl :=
  (Option.some_get _).symm

theorem rules_sound {p : Goal q} (o : Fin rules.length)
    (i : Instance (model q) decls rules[o] p.concl)
    (ih : ∀ s, let j := (sig q).hypothesis (judgment := p) (.inr ⟨o,i⟩) s
               j.hyps = [] → good q j.concl)
    (empty : p.hyps = []) : good q p.concl := by
  obtain ⟨ctx,hs,j⟩ := p
  change hs = [] at empty
  subst hs
  change Fin 4 at o
  match o with
  | ⟨0,_⟩ =>
    exact next_sound q "Read" "readChildren" (read_valid q) i
      (child_read q (p := ⟨ctx,[],j⟩) ⟨0,by decide⟩ i ⟨0,by decide⟩) (ih ⟨0,Nat.zero_lt_succ 0⟩ rfl)
  | ⟨1,_⟩ =>
    exact next_sound q "Match" "matchArguments" (solve_valid q) i
      (child_read q (p := ⟨ctx,[],j⟩) ⟨1,by decide⟩ i ⟨0,by decide⟩) (ih ⟨0,Nat.zero_lt_succ 0⟩ rfl)
  | ⟨2,_⟩ =>
    exact next_sound q "Apply" "applyRule" (apply_valid q) i
      (child_read q (p := ⟨ctx,[],j⟩) ⟨2,by decide⟩ i ⟨0,by decide⟩) (ih ⟨0,Nat.zero_lt_succ 0⟩ rfl)
  | ⟨3,_⟩ => exact finish_sound q i

theorem sound : ∀ {p : Goal q}, Derives q p → p.hyps = [] → good q p.concl
  | _, .node (.inl x) _, h => by
    have v := Var.transport h rfl x
    cases v
  | _, .node (.inr ⟨o,i⟩) ps, h => rules_sound q o i (fun s => sound (ps s)) h

def assign (s : State P) : Assign (State P) :=
  fun x => if x = "s" then some (0,s) else none

/-- Each constructor below supplies actual rule instances to the general
telescope semantics, with no side facts admitted as hypotheses. -/
def requested {r : Inference} {j : J q} (i : Instance (model q) decls r j)
    (s : Fin (slots r).length) : Goal q :=
  let leaf := (slots r)[s]
  let bs := (leaf.scope.map Prod.snd).reverse
  ⟨contexts.extAll (0 : Nat) bs,
    List.append ((readFacts (model q) decls leaf.scope.length i.assign leaf.facts).get
      (i.facts _ (List.getElem_mem _)))
      (weakenHyps (Jd := judgments (model q) decls) weakening.wk (Γ := (0 : Nat)) bs []),
    (readCall (model q) decls (names leaf.scope) i.assign leaf.call).get
      (i.premises _ (List.getElem_mem _))⟩

theorem introduce (o : Fin rules.length) {r : Inference} (eq : rules[o] = r)
    {s : State P} (i : Instance (model q) decls r (atState q s))
    (kids : ∀ p, Nonempty (Derives q (requested q i p))) :
    Nonempty (Derives q (query q s)) := by
  subst r
  exact ⟨.node (.inr ⟨o,i⟩) (fun p => Classical.choice (kids p))⟩

theorem advance (o : Fin rules.length) (n f : String) (eq : rules[o] = nextRule n f)
    {s t : State P} (h : operation q f s = some t)
    (child : Nonempty (Derives q (query q t))) : Nonempty (Derives q (query q s)) := by
  have hp : readCall (model q) decls [] (assign s) (call (unary f)) = some (atState q t) := by
    rw [read_unary]
    change readJ q (operation q f s) = _
    rw [h]
    rfl
  let i : Instance (model q) decls (nextRule n f) (atState q s) :=
    { assign := assign s
      concl := rfl
      premises := by
        intro l hl
        obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hl
        have : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show k < 1 from hk))
        subst k
        exact Option.isSome_iff_exists.mpr ⟨_,hp⟩
      facts := by
        intro l hl
        obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hl
        have : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show k < 1 from hk))
        subst k
        rfl
      conditions := fun _ h => absurd h List.not_mem_nil }
  apply introduce q o eq i
  rintro ⟨p,hp'⟩
  have : p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (show p < 1 from hp'))
  subst p
  have same : (requested q i ⟨0,hp'⟩).concl = atState q t := by
    have getEq {α : Type} {v : Option α} {x : α} (e : v = some x) (ok : v.isSome) :
        v.get ok = x := by subst v; rfl
    exact getEq hp (Option.isSome_iff_exists.mpr ⟨_,hp⟩)
  change Nonempty (Derives q ⟨(0 : Nat),[],(requested q i ⟨0,hp'⟩).concl⟩)
  rw [same]
  exact child

theorem finish (d : List P.J) (h : lookup q.hyps d q.root = some q.goal) :
    Nonempty (Derives q (query q (.walk d []))) := by
  let s := State.walk (P := P) d []
  let i : Instance (model q) decls finishRule (atState q s) :=
    { assign := assign s
      concl := by
        change readCall (model q) decls [] (assign s) (call (unary "finished")) = _
        rw [read_unary]
        change readJ q (finished q (.walk d [])) = _
        rw [finished,ite_eq_left h]
        rfl
      premises := fun _ h => absurd h List.not_mem_nil
      facts := fun _ h => absurd h List.not_mem_nil
      conditions := fun _ h => absurd h List.not_mem_nil }
  exact introduce q ⟨3,by decide⟩ rfl i fun p => Fin.elim0 p

theorem complete (pending : List (ImplicitNode P)) (done : List P.J)
    (ok : accepts q done pending) : Nonempty (Derives q (query q (.walk done pending))) := by
  induction pending generalizing done with
  | nil =>
    obtain ⟨ds,h,lookupRoot⟩ := ok
    change some done = some ds at h
    cases h
    exact finish q done lookupRoot
  | cons head rest ih =>
    obtain ⟨r,kids⟩ := head
    obtain ⟨s,read,t,matched,u,applied,more⟩ := (step q done r kids rest).mp ok
    refine advance q ⟨0,by decide⟩ "Read" "readChildren" rfl read ?_
    refine advance q ⟨1,by decide⟩ "Match" "matchArguments" rfl matched ?_
    refine advance q ⟨2,by decide⟩ "Apply" "applyRule" rfl applied ?_
    rw [readChildren] at read
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp read
    rw [matchArguments] at matched
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp matched
    rw [applyRule] at applied
    cases hi : P.inst r a with
    | none => simp [hi] at applied
    | some x =>
      obtain ⟨ps,c⟩ := x
      cases hd : discharge (lookup q.hyps done) ps kids <;> simp [hi,hd,guard] at applied
      subst u
      exact ih _ more

/-- An authored answer executes the actual rules selected by the reader. -/
def answers (input : Option (List Inference)) (proof : List (ImplicitNode P)) :=
  ∃ rs, input = some rs ∧ ∃ t,
    JudgmentCalls.returns (TelescopeCalls.Authored.compiled (model q) decls rs)
      (query q (.walk [] proof)) t

theorem transform_iff (proof : List (ImplicitNode P)) :
    answers q source proof ↔ checkImplicit q.matcher q.hyps proof q.root q.goal = true := by
  have terminal : checkImplicit q.matcher q.hyps proof q.root q.goal = true ↔
      accepts q [] proof := by
    unfold checkImplicit accepts
    cases replayImplicit q.matcher q.hyps [] proof <;> simp
  rw [terminal]
  unfold answers
  rw [source_read]
  simp only [Option.some.injEq,exists_eq_left',TelescopeCalls.Authored.answered]
  constructor
  · rintro ⟨d⟩
    obtain ⟨s,e,h⟩ := sound q d rfl
    have same : State.walk [] proof = s := (List.cons.inj (congrArg Prod.snd e)).1
    subst s
    exact h
  · exact complete q proof []

/-- The target calculus and its proof-checking algorithm have distinct
judgments. Existence of an accepting graph relates their conclusions. -/
theorem provable_iff (m : Matcher P) (hs : List P.J) (j : P.J) :
    (∃ proof root, answers ⟨m,hs,root,j⟩ source proof) ↔ Derivable P hs j := by
  simp only [transform_iff]
  exact checkImplicit_iff_derivable m hs j

theorem missing_source (proof : List (ImplicitNode P)) : ¬ answers q none proof := by
  simp [answers]

/-- A direct Finish proof has no recursive premises. -/
theorem finish_hypothesis (M : Matcher P) (j : P.J) :
    answers (P := P) ⟨M,[j],.hyp 0,j⟩ source [] := by
  rw [transform_iff (P := P)]
  simp [checkImplicit,replayImplicit,lookup]

theorem missing_hypothesis (M : Matcher P) (j : P.J) :
    ¬ answers (P := P) ⟨M,[],.hyp 0,j⟩ source [] := by
  rw [transform_iff (P := P)]
  simp [checkImplicit,replayImplicit,lookup]

open ProofReconstruction.Controls

theorem accepts_example :
    answers ⟨matcher,[.w 3],.node 1,.t 4⟩ source [(.wsucc,[.hyp 0]),(.t0,[.node 0])] :=
  (transform_iff (P := pres) ⟨matcher,[.w 3],.node 1,.t 4⟩
    [(.wsucc,[.hyp 0]),(.t0,[.node 0])]).mpr (by decide)

theorem rejects_forward :
    ¬ answers ⟨matcher,[],.node 0,.t 0⟩ source [(.t0,[.node 1]),(.w0,[])] := by
  rw [transform_iff (P := pres)]
  decide

#print axioms source_read
#print axioms transform_iff
#print axioms provable_iff

end Mettapedia.Logic.TierZero.ReconstructionSource
