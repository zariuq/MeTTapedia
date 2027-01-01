module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStep

/-!
# Agreement of fixed and schematic step queries at a given source

An unconditional match can transfer unchanged. A match with a closed first
request may be discarded if no left side matches the requested term. This is
a sufficient test at one source, independent of the external relations.

The recursive criterion also handles guarded internal boundaries.
At an equational boundary the comparison follows each permitted
redex and the presented provider replies. At a listed boundary it
only needs the redexes offered by the list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax Match Engine

namespace Inputs

/-- A closed call which cannot start. A request still missing a binding
may have different instances for different answers. -/
def blockedRequest (i : Inputs) (L : LanguageDef.Source) (f : Frame) (bs : Bindings) (p : Premise) : Bool :=
  match stepEndpoints p with
  | none => false
  | some (s, _) => (missing bs s).isEmpty &&
      (i.request? f bs (i.level f p) s []).all fun t =>
        L.rewrites.all fun r => (i.matchLeft r t).isEmpty

theorem blockedRequest_impossible {i : Inputs} {L : LanguageDef.Source} {f : Frame} {bs : Bindings}
    {p : Premise} {E : RelationEnv} {w : Witness} {result : Bindings}
    (stop : i.blockedRequest L f bs p = true)
    (valid : PremiseValid i E L f bs p w result) : False := by
  cases valid with
  | base base _ => cases p <;> simp [isBase, blockedRequest, stepEndpoints] at base stop
  | forAll _ _ => cases stop
  | @step _ _ _ _ _ s _ t _ _ endpoints request child _ _ =>
    rw [blockedRequest, endpoints] at stop
    obtain ⟨closed, dead⟩ := Bool.and_eq_true_iff.mp stop
    have empty := List.isEmpty_iff.mp closed
    have stable : i.enter? bs s result = i.enter? bs s [] := by
      cases i <;> simp [enter?, empty, additions]
    unfold request? at request
    rw [stable] at request
    change i.request? f bs (i.level f p) s [] = some t at request
    rw [request] at dead
    cases child with
    | rule found matched _ _ =>
      have none := List.isEmpty_iff.mp (List.all_eq_true.mp
        (show L.rewrites.all (fun r => (i.matchLeft r t).isEmpty) = true from dead)
        _ (List.mem_of_getElem? found))
      rw [none] at matched
      contradiction

/-- Inspect all matches, preserving their initial bindings and reducts. -/
def transfersAt (i k : Inputs) (L : LanguageDef.Source) (s : Pattern) : Bool :=
  L.rewrites.all fun r => (i.matchLeft r s).all fun b =>
    match r.premises with
    | [] => decide (b ∈ k.matchLeft r s) && decide (ruleReduct? r b i = ruleReduct? r b k)
    | p :: _ => i.blockedRequest L (i.start r) b p

theorem transfer {i k : Inputs} {E : RelationEnv} {L : LanguageDef.Source} {s t : Pattern} {w : Witness}
    (checked : i.transfersAt k L s = true) (seen : StepValid i E L s w t) :
    StepValid k E L s w t := by
  cases seen with
  | @rule _ _ index r initial final witnesses found matched ps out =>
    have ok := List.all_eq_true.mp
      (List.all_eq_true.mp checked _ (List.mem_of_getElem? found)) _ matched
    cases e : r.premises with
    | nil =>
      rw [e] at ps ok
      cases ps
      obtain ⟨other, same⟩ := Bool.and_eq_true_iff.mp ok
      rw [of_decide_eq_true same] at out
      refine .rule found (of_decide_eq_true other) ?_ out
      rw [e]
      exact .nil _
    | cons p tail =>
      rw [e] at ps ok
      cases ps with
      | cons first _ => exact (blockedRequest_impossible ok first).elim

end Inputs

theorem fixed_iff_step_of_transfers {L : LanguageDef.Source} {s : Pattern}
    (forward : Inputs.literal.transfersAt .schematic L s = true)
    (backward : Inputs.schematic.transfersAt .literal L s = true) (E : RelationEnv) (t : Pattern) :
    Fixed.Step E L s t ↔ Step E L s t :=
  ⟨fun ⟨w, h⟩ => ⟨w, Inputs.transfer forward h⟩, fun ⟨w, h⟩ => ⟨w, Inputs.transfer backward h⟩⟩

/-! ## Recursive agreement at supplied requests

The invariant on calls is an arbitrary region of input terms. A
premise may extend the assignment. Its postcondition is needed only
at the next premise. The local conditions concern matching, movement
between scopes and the primitive relations, without testing recursive
derivability or imposing a bound on the depth of a call.
-/

namespace Inputs

variable {E : RelationEnv} {L : LanguageDef.Source} {Q : Pattern → Prop} {i j : Inputs}

/-- A supplied request reads its variables from the current assignments.
The choice of outputs cannot affect the request. -/
theorem supplied {bs : Bindings} {s : Pattern} (known : missing bs s = [])
    (i : Inputs) (sites : Frame) (level : ℕ) (result : Bindings) :
    i.request? sites bs level s result = i.send sites bs level s := by
  cases i with
  | literal => rfl
  | schematic =>
    simp [request?,enter?,known,additions,mergeBindings]

def Reply (i : Inputs) (f : Frame) (bs : Bindings) (p : Premise) (s t y : Pattern)
    (matched result : Bindings) :=
  matched ∈ i.outputs f (i.level f p) t y (i.enter? bs s result) ∧
    i.resolve? bs s matched result = some result

/-- The subquery must remain in the comparison domain for every
presentation admissible at this particular call. -/
def AtInput (mode : InternalBoundaryPolicy) (Q : Pattern → Prop) (x : Pattern) : Prop :=
  match mode with
  | .presentation => Q x
  | .equational T => ∀ y, T.r x y → Q y
  | .presented choices => ∀ y ∈ choices x, Q y

def AtGuard (mode : InternalBoundaryPolicy) (ctx : Option Frame)
    (env : RelationEnv) (lang : LanguageDef.Source) (bs : Bindings) (p : Premise) (out : Bindings) : Prop :=
  match mode with
  | .presentation => out ∈ Guard.observe ctx env lang bs p
  | .equational T =>
    match p with
    | .relationQuery name args => PresentedQuery T env lang bs name args out ctx
    | _ => out ∈ Guard.observe ctx env lang bs p
  | .presented choices =>
    match p with
    | .relationQuery name args => out ∈ presentedQueryStep choices env lang bs name args ctx
    | _ => out ∈ Guard.observe ctx env lang bs p

/-- Sufficient local conditions for reading one occurrence. All elements
of an iteration are checked in their own frames. Its assignments stay
local to that iteration. -/
inductive Port (Q : Pattern → Prop) (E : RelationEnv) (L : LanguageDef.Source) (i j : Inputs) :
    Frame → Frame → Bindings → Premise → (Bindings → Prop) → optParam InternalBoundaryPolicy .presentation → Prop
  | intro {mode f g bs p} {post : Bindings → Prop}
      (query : isBase p = true → ∀ result, AtGuard mode (i.scope f) E L bs p result →
        AtGuard mode (j.scope g) E L bs p result ∧ post result)
      (call : ∀ s t, stepEndpoints p = some (s,t) →
        missing bs s = [] ∧
        ∀ x, i.send f bs (i.level f p) s = some x →
          AtInput mode Q x ∧ j.send g bs (j.level g p) s = some x ∧
          ∀ y matched result, Reply i f bs p s t y matched result →
            Reply j g bs p s t y matched result ∧ post result)
      (out : ∀ c v b, p = .forAll c v b → ∀ k xs, bs.lookup c = some (.collection k xs none) → post bs)
      (each : ∀ c v b, p = .forAll c v b → ∀ k xs, bs.lookup c = some (.collection k xs none) →
        ∀ x ∈ xs, Port Q E L i j (i.localSites f c v b) (j.localSites g c v b)
          (bindParameter bs v x) b (fun _ => post bs) mode) :
      Port Q E L i j f g bs p post mode

inductive Ports (Q : Pattern → Prop) (E : RelationEnv) (L : LanguageDef.Source) (i j : Inputs) :
    Frame → Frame → Bindings → List Premise → (Bindings → Prop) →
      optParam InternalBoundaryPolicy .presentation → Prop
  | nil {mode f g bs} {post : Bindings → Prop} : post bs → Ports Q E L i j f g bs [] post mode
  | cons {mode f g bs p ps mid post} : Port Q E L i j f g bs p mid mode →
      (∀ next, mid next → Ports Q E L i j (i.next f) (j.next g) next ps post mode) →
      Ports Q E L i j f g bs (p :: ps) post mode

def CompatibleOn (Q : Pattern → Prop) (E : RelationEnv) (L : LanguageDef.Source) (i j : Inputs)
    (mode : InternalBoundaryPolicy := .presentation) :=
  ∀ s, Q s → ∀ r ∈ L.rewrites, ∀ bs ∈ i.matchLeft r s,
    bs ∈ j.matchLeft r s ∧ Ports Q E L i j (i.start r) (j.start r) bs r.premises
      (fun final => ruleReduct? r final i = ruleReduct? r final j) mode

namespace CompatibleOn

mutual
theorem step {mode : InternalBoundaryPolicy} (h : CompatibleOn Q E L i j mode) :
    ∀ (w : Witness) {s t : Pattern}, Q s → i.StepValid E L s w t mode → j.StepValid E L s w t mode
  | .rule _ bs ws, _, _, q, ok => by
    cases ok with
    | @rule _ _ k r _ final _ found matched ps out =>
      obtain ⟨entry,agree⟩ := h _ q r (List.mem_of_getElem? found) bs matched
      obtain ⟨ran,eq⟩ := sequence h ws agree ps
      exact .rule found entry ran (eq.symm.trans out)
    | @equationalRule _ _ _ k r _ final _ found matched ps out =>
      obtain ⟨entry,agree⟩ := h _ q r (List.mem_of_getElem? found) bs matched
      obtain ⟨ran,eq⟩ := sequence h ws agree ps
      exact .equationalRule found entry ran (eq.symm.trans out)
    | @presentedRule _ _ _ k r _ final _ found matched ps out =>
      obtain ⟨entry,agree⟩ := h _ q r (List.mem_of_getElem? found) bs matched
      obtain ⟨ran,eq⟩ := sequence h ws agree ps
      exact .presentedRule found entry ran (eq.symm.trans out)
  | .base .., _, _, _, ok | .premiseStep .., _, _, _, ok | .forAll .., _, _, _, ok => by cases ok

theorem sequence {mode : InternalBoundaryPolicy} (h : CompatibleOn Q E L i j mode) :
    ∀ (ws : List Witness) {f g bs ps post final}, Ports Q E L i j f g bs ps post mode →
      i.PremisesValid E L f bs ps ws final mode → j.PremisesValid E L g bs ps ws final mode ∧ post final
  | [], _, _, _, _, _, _, agree, ok => by
    cases ok <;> cases agree with | nil last => exact ⟨by constructor,last⟩
  | w :: ws, _, _, _, _, _, _, agree, ok => by
    cases ok with
    | cons one rest =>
      cases agree with
      | cons first later =>
        obtain ⟨hit,next⟩ := premise h w first one
        obtain ⟨tail,last⟩ := sequence h ws (later _ next) rest
        exact ⟨.cons hit tail,last⟩
    | equationalCons one rest =>
      cases agree with
      | cons first later =>
        obtain ⟨hit,next⟩ := premise h w first one
        obtain ⟨tail,last⟩ := sequence h ws (later _ next) rest
        exact ⟨.equationalCons hit tail,last⟩
    | presentedCons one rest =>
      cases agree with
      | cons first later =>
        obtain ⟨hit,next⟩ := premise h w first one
        obtain ⟨tail,last⟩ := sequence h ws (later _ next) rest
        exact ⟨.presentedCons hit tail,last⟩

theorem premise {mode : InternalBoundaryPolicy} (h : CompatibleOn Q E L i j mode) :
    ∀ (w : Witness) {f g bs p post final}, Port Q E L i j f g bs p post mode →
      i.PremiseValid E L f bs p w final mode → j.PremiseValid E L g bs p w final mode ∧ post final
  | .base _, _, _, _, _, _, _, agree, ok => by
    obtain ⟨query,_,_,_⟩ := agree
    cases ok with
    | base base mem =>
      obtain ⟨hit,last⟩ := query base _ mem
      exact ⟨.base base hit,last⟩
    | equationalFreshness mem =>
      obtain ⟨hit,last⟩ := query rfl _ mem
      exact ⟨.equationalFreshness hit,last⟩
    | equationalQuery mem =>
      obtain ⟨hit,last⟩ := query rfl _ mem
      exact ⟨.equationalQuery hit,last⟩
    | presentedFreshness mem =>
      obtain ⟨hit,last⟩ := query rfl _ mem
      exact ⟨.presentedFreshness hit,last⟩
    | presentedQuery mem =>
      obtain ⟨hit,last⟩ := query rfl _ mem
      exact ⟨.presentedQuery hit,last⟩
  | .premiseStep child y matched result, _, _, _, _, _, _, agree, ok => by
    obtain ⟨_,call,_,_⟩ := agree
    cases ok with
    | step endpoints sent below got merged =>
      obtain ⟨known,go⟩ := call _ _ endpoints
      rw [supplied known] at sent
      obtain ⟨here,request,after⟩ := go _ sent
      obtain ⟨⟨received,resolved⟩,done⟩ := after y matched _ ⟨got,merged⟩
      exact ⟨.step endpoints ((supplied known _ _ _ _).trans request) (step h child here below)
        received resolved,done⟩
    | equationalStep endpoints sent input below output got merged =>
      obtain ⟨known,go⟩ := call _ _ endpoints
      rw [supplied known] at sent
      obtain ⟨here,request,after⟩ := go _ sent
      obtain ⟨shown,same,got⟩ := got
      obtain ⟨⟨received,resolved⟩,done⟩ := after shown matched _ ⟨got,merged⟩
      exact ⟨.equationalStep endpoints ((supplied known _ _ _ _).trans request) input
        (step h child (here _ input) below) output ⟨_,same,received⟩ resolved,done⟩
    | presentedStep endpoints sent input below output got merged =>
      obtain ⟨known,go⟩ := call _ _ endpoints
      rw [supplied known] at sent
      obtain ⟨here,request,after⟩ := go _ sent
      obtain ⟨⟨received,resolved⟩,done⟩ := after y matched _ ⟨got,merged⟩
      exact ⟨.presentedStep endpoints ((supplied known _ _ _ _).trans request) input
        (step h child (here _ input) below) output received resolved,done⟩
  | .forAll ws, _, _, _, _, _, _, agree, ok => by
    obtain ⟨_,_,out,each⟩ := agree
    cases ok with
    | forAll values all =>
      exact ⟨.forAll values (members h ws (each _ _ _ rfl _ _ values) all),out _ _ _ rfl _ _ values⟩
    | equationalForAll values all =>
      exact ⟨.equationalForAll values (members h ws (each _ _ _ rfl _ _ values) all),out _ _ _ rfl _ _ values⟩
    | presentedForAll values all =>
      exact ⟨.presentedForAll values (members h ws (each _ _ _ rfl _ _ values) all),out _ _ _ rfl _ _ values⟩
  | .rule .., _, _, _, _, _, _, _, ok => by cases ok

theorem members {mode : InternalBoundaryPolicy} (h : CompatibleOn Q E L i j mode) :
    ∀ (ws : List Witness) {f g bs v b xs post},
      (∀ x ∈ xs, Port Q E L i j f g (bindParameter bs v x) b post mode) →
      i.ForAllValid E L f bs v b xs ws mode → j.ForAllValid E L g bs v b xs ws mode
  | [], _, _, _, _, _, _, _, _, ok => by cases ok <;> constructor
  | w :: ws, _, _, _, _, _, _, _, agree, ok => by
    cases ok with
    | cons first rest =>
      exact .cons (premise h w (agree _ List.mem_cons_self) first).1
        (members h ws (fun _ seen => agree _ (List.mem_cons_of_mem _ seen)) rest)
    | equationalCons first rest =>
      exact .equationalCons (premise h w (agree _ List.mem_cons_self) first).1
        (members h ws (fun _ seen => agree _ (List.mem_cons_of_mem _ seen)) rest)
    | presentedCons first rest =>
      exact .presentedCons (premise h w (agree _ List.mem_cons_self) first).1
        (members h ws (fun _ seen => agree _ (List.mem_cons_of_mem _ seen)) rest)
end

end CompatibleOn

/-- The witness, including each final binding and child witness,
is unchanged. This criterion applies also to internal equational
calls and to calls with a supplied menu of presentations. -/
theorem valid_on {mode : InternalBoundaryPolicy}
    (toPublic : CompatibleOn Q E L .literal .schematic mode)
    (toFixed : CompatibleOn Q E L .schematic .literal mode)
    {s t : Pattern} (inside : Q s) (w : Witness) :
    Inputs.literal.StepValid E L s w t mode ↔ Inputs.schematic.StepValid E L s w t mode :=
  ⟨toPublic.step w inside,toFixed.step w inside⟩

theorem agree_on (toPublic : CompatibleOn Q E L .literal .schematic)
    (toFixed : CompatibleOn Q E L .schematic .literal) {s : Pattern} (inside : Q s) (w : Witness) :
    Inputs.literal.checkStep E L s w = Inputs.schematic.checkStep E L s w := by
  apply Option.ext
  intro t
  rw [Inputs.checkStep_eq_some_iff,Inputs.checkStep_eq_some_iff]
  exact valid_on toPublic toFixed inside w

#print axioms valid_on
#print axioms agree_on
end Inputs

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
