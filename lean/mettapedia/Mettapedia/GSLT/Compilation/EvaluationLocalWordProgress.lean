module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordSestoft
public import Mettapedia.GSLT.Control.LocalStrategyProgress

/-! # Finite return or an infinite computation for every qualified lambda input

Valid fields persist when a sibling is replaced or a subsidiary returns.
A beta candidate is unique and capture-avoiding substitution preserves the
input domain. Thus no reachable frame can become stuck in these seven modes.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationLocalWords.SestoftAgreement
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Control.Sestoft Control.LocalStrategy
variable {p : Program} {s : Bool}

private inductive Head where | atom | lam | app

private inductive Shape (s : Bool) : Head → Pattern → Prop where
  | free (x) : Shape s .atom (.fvar x)
  | bound (i) : Shape s .atom (.bvar i)
  | ok : Shape s .atom (.apply "Ok" [])
  | abs (d) {b} (term : Term s b) : Shape s .lam (lam d b)
  | apply {f a} (ft : Term s f) (at_ : Term s a) : Shape s .app (app s f a)

private theorem Shape.term {h t} (shape : Shape s h t) : Term s t := by
  cases shape <;> constructor <;> assumption

private inductive Field : Head → String → Prop where
  | function : Field .app "function"
  | argument : Field .app "argument"
  | body : Field .lam "body"

private theorem locate (law : Laws p s) {h f t} (field : Field h f) (shape : Shape s h t) :
    ∃ x, p.interface.locate t f = some x ∧ Term s x.child ∧ ∀ v, Term s v → Shape s h (x.put v) := by
  cases field with
  | function =>
    cases shape with | apply ft at_ => exact ⟨_,law.funPlace ..,ft,fun _ y => .apply y at_⟩
  | argument =>
    cases shape with | apply ft at_ => exact ⟨_,law.argPlace ..,at_,fun _ y => .apply ft y⟩
  | body =>
    cases shape with | abs d bt => exact ⟨_,law.bodyPlace ..,bt,fun _ y => .abs d y⟩

def Active (p : Program) (key : String) := ∃ m : Reading, m.key = key ∧ available p m = true

private def Legal (p : Program) (head : Head) (key : String) : Item String String → Prop
  | .root => True
  | .field f sub => Field head f ∧ Active p (sub.getD key)
  | .guarded g f sub => Field head g.field ∧ Field head f ∧ Active p (sub.getD key)

private theorem app_legal (law : Laws p s) {m : Reading} (active : available p m = true) :
    ∀ op ∈ applicationWord m, Legal p .app m.key op := by
  have self : Active p m.key := ⟨_,rfl,active⟩
  have sub : Active p m.subsidiary.key := ⟨_,rfl,law.subsidiary active⟩
  cases m <;> simp only [applicationWord,List.mem_cons,List.not_mem_nil,or_false] <;>
    intro op included <;> rcases included with (rfl | rfl | rfl | rfl) <;>
    simp_all [Legal,Reading.subsidiary,Field.function,Field.argument]

private theorem lam_legal {m : Reading} (active : available p m = true) :
    ∀ op ∈ lambdaWord m, Legal p .lam m.key op := by
  intro op inside
  cases h : m.underBinder <;> simp [lambdaWord,h] at inside <;> subst op
  · trivial
  · exact ⟨.body,m,rfl,active⟩

theorem frontier (law : Laws p s) {t} (term : Term s t) :
    p.interface.roots t = [] ∨ ∃ e, p.interface.roots t = [e] ∧ Term s e.2 := by
  rw [law.scan]
  cases found : Beta.redex? (names s) t with
  | none => exact Or.inl (by simp [Beta.contractum,found])
  | some triple =>
    obtain ⟨d,b,a⟩ := triple
    obtain rfl := (Beta.redex_iff ..).mp found
    have parts {f a} (h : Term s (app s f a)) : Term s f ∧ Term s a := by
      generalize eq : app s f a = t at h
      cases h <;> cases s <;> simp [app,lam] at eq
      all_goals obtain ⟨rfl,rfl⟩ := eq; exact ⟨by assumption,by assumption⟩
    obtain ⟨ft,at_⟩ := parts term
    exact Or.inr ⟨(witness s d b a,Substitution.instantiateBVar a b),by simp [Beta.contractum,found,witness],ft.body.substitute at_ 0⟩

private theorem ready_word (law : Laws p s) {m : Reading} (active : available p m = true) {head : Head} (word : Word)
    (legal : ∀ op ∈ word, Legal p head m.key op) {t} (shape : Shape s head t) :
    Progress.Ready p.interface (Active p) (Term s) m.key t (inspect p.interface m.key t word) := by
  induction word generalizing t with
  | nil =>
    rw [(inspect_iff ..).mpr (Offers.value (law.accepts active t))]
    exact .value shape.term
  | cons op tail ih =>
    have first := legal op List.mem_cons_self
    have rest : ∀ i ∈ tail, Legal p head m.key i := fun i inside => legal i (List.mem_cons_of_mem _ inside)
    cases op with
    | root =>
      obtain empty | ⟨e,found,typed⟩ := frontier law shape.term
      · rw [inspect,empty]; exact ih rest shape
      · rw [(inspect_iff ..).mpr (Offers.fire found)]
        exact .root typed
    | field f sub =>
      obtain ⟨where_,mode⟩ := first
      obtain ⟨x,yes,child,put⟩ := locate law where_ shape
      rw [(inspect_iff ..).mpr (Offers.child yes)]
      exact .child mode child (fun v typed => ih rest (put v typed))
    | guarded g f sub =>
      obtain ⟨guard_,where_,mode⟩ := first
      obtain ⟨probe,atProbe,_,_⟩ := locate law guard_ shape
      have read : test p.interface t g = some (p.interface.hasHead probe.child g.head == g.positive) := by
        simp [test,atProbe]
      cases pass : (p.interface.hasHead probe.child g.head == g.positive) with
      | false =>
        rw [pass] at read
        rw [inspect,read]
        exact ih rest shape
      | true =>
        rw [pass] at read
        obtain ⟨x,yes,child,put⟩ := locate law where_ shape
        rw [(inspect_iff ..).mpr (Offers.guardHit read yes)]
        exact .child mode child (fun v typed => ih rest (put v typed))

theorem total (law : Laws p s) : Progress.Total p.interface (Active p) (Term s) := by
  rintro _ t ⟨m,rfl,active⟩ term
  have onlyRoot : ∀ i ∈ ([.root] : Word), Legal p .atom m.key i := by
    intro i hi; obtain rfl := List.mem_singleton.mp hi; trivial
  cases term with
  | free x => exact ready_word law active _ onlyRoot (.free x)
  | bound i => exact ready_word law active _ onlyRoot (.bound i)
  | ok => rw [law.okWord active]; exact ready_word law active _ onlyRoot .ok
  | abs d bt => rw [law.absWord active]; exact ready_word law active _ (lam_legal active) (.abs d bt)
  | apply ft at_ => rw [law.appWord active]; exact ready_word law active _ (app_legal law active) (.apply ft at_)

/-- The stream consists of actual stack-machine transitions. The conclusion
also covers growing computations which never repeat a configuration. -/
theorem Verified.infinite_iff {m s} (checked : Verified m s) {t} (well : Term s t) :
    (∃ stream : Nat → Config Pattern String String Witness m.key, stream 0 = .search (.eval t .nil) ∧
      ∀ n, ((machine checked.program.interface).machine m.key).step (stream n) = [stream (n+1)]) ↔
      ∀ w v, ¬Derives s (witness s) m t w v := by
  rw [Progress.infinite_iff (total checked.laws) (show Active checked.program m.key from ⟨_,rfl,checked.availableKey⟩) well]
  exact forall_congr' fun w => forall_congr' fun v => not_congr (checked.bigStep well v w)

/-- The input-shape condition is essential. Asking for a missing function
field in a raw App blocks one transition after loading. -/
theorem Verified.malformed_app_blocked {s} (checked : Verified .byName s) :
    let bad := Pattern.apply "App" []
    let m := Reading.key .byName
    let sys := (machine checked.program.interface).machine m
    sys.step (.search (.eval bad .nil)) = [.blocked .nil bad] ∧
      sys.step (.blocked (kind := m) .nil bad) = [] := by
  let bad := Pattern.apply "App" []
  obtain ⟨decl,found⟩ := Option.isSome_iff_exists.mp checked.availableKey
  have ops : checked.program.interface.word (Reading.key .byName) bad = [.field "function",.root] := by
    simp [bad, Program.interface, Strategies.interface, Strategies.word, Program.strategies, found,
      (checked.laws.mode _ _ found).2.2.1, applicationWord]
  have noField : checked.program.interface.locate bad "function" = none := by
    cases s <;> simp only [bad, Program.interface, Strategies.interface, Program.strategies, place,
      checked.laws.functionFields, bind, Except.toOption, Option.bind] <;> rfl
  have blocked := (inspect_iff checked.program.interface (Reading.key .byName) bad _ _).mpr (Offers.missing (m := (none : Option String)) (rest := [.root]) noField)
  change [Mettapedia.Machines.Refocusing.Configuration.dispatch _ (Offer.decision _ bad
    (inspect checked.program.interface _ bad (checked.program.interface.word _ bad)))] = _ ∧ [] = _
  rw [ops,blocked]
  exact ⟨rfl,rfl⟩

/-- G = λx. (x x) x. -/
def grower (s : Bool) :=
  lam none (app s (app s (.bvar 0) (.bvar 0)) (.bvar 0))

/-- The by-name head redex reproduces itself with one additional pending argument.
The independent equations have no finite answer at any unfolding depth. -/
theorem growing_no_return (s : Bool) (n : Nat) :
    let g := grower s
    let seed := app s g g
    evaluate s (witness s) n .byName seed = none ∧
      evaluate s (witness s) n .byName (app s seed g) = none := by
  have substituted : Substitution.instantiateBVar (grower s)
      (app s (app s (.bvar 0) (.bvar 0)) (.bvar 0)) = app s (app s (grower s) (grower s)) (grower s) := by
    cases s <;> simp [app,Substitution.instantiateBVar,Substitution.instantiateBVarAt,Substitution.liftBVars_zero]
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨seed,extra⟩ := ih
    have read (f a) : evaluate s (witness s) (n+1) .byName (app s f a) =
        application s (witness s) (evaluate s (witness s) n) .byName f a := by cases s <;> rfl
    constructor
    · rw [read]
      cases n with
      | zero => rfl
      | succ k =>
        have head : evaluate s (witness s) (k+1) .byName (grower s) = inject (grower s) := rfl
        have view : abs? (grower s) = some (none,app s (app s (.bvar 0) (.bvar 0)) (.bvar 0)) := rfl
        simp [application,Reading.subsidiary,head,resume,inject,view,Reading.strictBeta,Control.Sestoft.optional,substituted,extra]
    · rw [read]
      simp [application,Reading.subsidiary,seed,resume]

theorem Verified.growing_stream {s} (checked : Verified .byName s) :
    let g := grower s
    ∃ stream : Nat → Config Pattern String String Witness (Reading.key .byName),
      stream 0 = .search (.eval (app s g g) .nil) ∧
      ∀ n, ((machine checked.program.interface).machine (Reading.key .byName)).step (stream n) = [stream (n+1)] := by
  have b : Term s (.bvar 0) := .bound 0
  have g : Term s (grower s) := .abs none (.apply (.apply b b) b)
  apply (checked.infinite_iff (.apply g g)).mpr
  intro w v h
  obtain ⟨n,done_⟩ := (derives_iff (.apply g g)).mp h
  rw [(growing_no_return s n).1] at done_
  contradiction

end Mettapedia.GSLT.Compilation.EvaluationLocalWords.SestoftAgreement
