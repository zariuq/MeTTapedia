module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.TheoryPages

/-!
# The text of a theory

`Text` is a theory as an author writes it: constants with their types, and equations with their unknowns.
`Text.theory` is the same as a signature of the λΠ-calculus modulo rewriting, with the equations as rewrite rules.
`Text.Proper` says that the text is in order, and `Text.test` computes it.

`Text.inferences` lists what the reader finds on Dedukti's page when it is extended by such a text: the equation and
the inferences of the logic, one inference for each equation, and one for the type of each constant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Theories
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dedukti (Theory RewriteRule wellScopedTest wellScoped_of_test)
open Mettapedia.OSLF.Binding hiding instantiate Ctx
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub weakenSub)
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.OSLF.Binding.ContextualFamily.OpenAssignment (act actArgs act_rename rename_act)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricSource (ParameterTerms frame)
open ParametricDecode (Declarations)
open FamilyFormation (Reading equation written_eq)
open GuardedPremises (Query Facts supply unit empty)
open SortInstantiation (strictAt)
open SimpleTypes (Symbols Operations otherPage Over)

variable {cs : List String} {U V : Type}

/-! ## Terms on the page -/

section
variable {F : Frame (Constructor.signature (Terms cs) U)} {Γ : List (Ty H U)}

/-- The terms of the page in the context `Γ`, over the unknowns or names of `F`. -/
abbrev T (F : Frame (Constructor.signature (Terms cs) U)) (Γ : List (Ty H U)) (a : Ty H U) :=
  Term (ParameterTerms (Terms cs) F) Γ a

/-- The universe `Type`. -/
def type : T F Γ univ := .op (.inl ⟨.declared ⟨.inl ⟨0, inside cs (by decide)⟩, noSorts⟩, rfl⟩) .nil
/-- The universe `Kind`. -/
def kind : T F Γ univ := .op (.inl ⟨.declared ⟨.inl ⟨1, inside cs (by decide)⟩, noSorts⟩, rfl⟩) .nil
/-- A universe as an expression. -/
def sort (s : T F Γ univ) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl ⟨2, inside cs (by decide)⟩, noSorts⟩, rfl⟩) (.cons s .nil)
/-- `Πx:A. B`. -/
def Pi (A : T F Γ expr) (B : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl ⟨3, inside cs (by decide)⟩, noSorts⟩, rfl⟩)
    (show Args (ParameterTerms (Terms cs) F) [([], expr), ([expr], expr)] Γ from .cons (bs := []) A (.cons B .nil))
/-- `λx:A. t`. -/
def Lam (A : T F Γ expr) (t : T F (expr :: Γ) expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl ⟨4, inside cs (by decide)⟩, noSorts⟩, rfl⟩)
    (show Args (ParameterTerms (Terms cs) F) [([], expr), ([expr], expr)] Γ from .cons (bs := []) A (.cons t .nil))
/-- `f a`. -/
def App (f a : T F Γ expr) : T F Γ expr :=
  .op (.inl ⟨.declared ⟨.inl ⟨5, inside cs (by decide)⟩, noSorts⟩, rfl⟩) (.cons f (.cons a .nil))
/-- A constant of the theory. -/
def constant (j : Fin cs.length) : T F Γ expr :=
  .op (.inl (symbol j)) (castArgsArity (T := ParameterTerms (Terms cs) F) (symbol_places j) .nil)

/-- The judgments of the page in the context `Γ`. The judgment is the one of the logic. -/
abbrev J (F : Frame (Constructor.signature (Terms cs) U)) (Γ : List (Ty H U)) :=
  HypotheticalJudgments.JudgmentAt (SortInstantiation.arities (Terms cs) Judged U) F Γ

/-- `t ∈ A`. -/
def typed (t A : T F Γ expr) : J F Γ := ⟨⟨.inl (0 : Fin 1), noSorts⟩, .cons t (.cons A .nil)⟩

/-- `l == r` as the reader writes it, with the sorts of its two ends. -/
def written {a : Ty H U} (l r : T F Γ a) : J F Γ :=
  ⟨⟨.inr (.holds .equation), fun x => if x.val = "A" then a else a⟩, .cons l (.cons r .nil)⟩

/-! ### Terms of the calculus -/

/-- A sort of the calculus as a universe of the page. -/
def universeOf : LF.Srt → T F Γ univ
  | .type => type
  | .kind => kind

/-- An expression for each index. -/
abbrev Choice (F : Frame (Constructor.signature (Terms cs) U)) (Γ : List (Ty H U)) := Nat → T F Γ expr

/-- Below a binder: the new variable, and the earlier expressions weakened. -/
def Choice.bound (κ : Choice F Γ) : Choice F (expr :: Γ)
  | 0 => .var .zero
  | i + 1 => weaken (S := ParameterTerms (Terms cs) F) (κ i)

/-- An expression for each constant that the theory does not have. -/
abbrev Others (F : Frame (Constructor.signature (Terms cs) U)) :=
  ∀ Γ : List (Ty H U), {c : String // c ∉ cs} → T F Γ expr

/-- **A term as an expression of the page**: the constants of the theory are its operations. -/
def encode (other : Others F) : {Γ : List (Ty H U)} → Choice F Γ → LF.Term → T F Γ expr
  | _, κ, .var i => κ i
  | Γ, _, .con c => if h : c ∈ cs then constant ⟨cs.idxOf c, List.idxOf_lt_length_of_mem h⟩ else other Γ ⟨c, h⟩
  | _, _, .srt s => sort (universeOf s)
  | _, κ, .pi A P => Pi (encode other κ A) (encode other κ.bound P)
  | _, κ, .lam A t => Lam (encode other κ A) (encode other κ.bound t)
  | _, κ, .app f a => App (encode other κ f) (encode other κ a)

theorem encode_declared (other : Others F) (κ : Choice F Γ) {c : String} (h : c ∈ cs) :
    encode other κ (.con c) = constant ⟨cs.idxOf c, List.idxOf_lt_length_of_mem h⟩ := dite_eq_left h

theorem encode_other (other : Others F) (κ : Choice F Γ) {c : String} (h : c ∉ cs) :
    encode other κ (.con c) = other Γ ⟨c, h⟩ := dite_eq_right h

/-- An unknown without arguments. -/
def nullary {b : Ty H U} (n : F.Names) (h : F.arity n = ([], b)) : T F Γ b :=
  cast (congrArg (fun p : List (Ty H U) × Ty H U => T F Γ p.2) h)
    (.op (.inr (.mk n)) (cast (congrArg (fun p : List (Ty H U) × Ty H U =>
      Args (ParameterTerms (Terms cs) F) (p.1.map fun s => ([], s)) Γ) h.symm) .nil))
end

/-! ## The text of a theory -/

/-- **A theory**: constants, each with its type, and equations, each with the names of its unknowns. In the sides of an
equation the last unknown has the index 0. -/
structure Text where
  constants : List (String × LF.Term)
  equations : List (List String × LF.Term × LF.Term)

theorem mem_of_lookup {α : Type} {c : String} {a : α} {l : List (String × α)} (found : l.lookup c = some a) :
    (c, a) ∈ l := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  exact List.mem_append_right _ List.mem_cons_self

theorem lookup_of_mem {α : Type} : {l : List (String × α)} → (l.map Prod.fst).Nodup → {d : String × α} → d ∈ l →
    l.lookup d.1 = some d.2
  | [], _, _, mem => absurd mem List.not_mem_nil
  | e :: l, distinct, d, mem => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp mem with rfl | inside
    · simp [List.lookup]
    · have other : d.1 ≠ e.1 := fun same => distinct.1 (same ▸ List.mem_map_of_mem inside)
      simp only [List.lookup, beq_eq_false_iff_ne.mpr other]
      exact lookup_of_mem distinct.2 inside

namespace Text
variable (X : Text)

/-- The names of the constants. -/
abbrev declared : List String := X.constants.map Prod.fst

/-- **The theory as a signature of the λΠ-calculus modulo rewriting**: each constant has its type, none has a
definition, and the equations are the rewrite rules. -/
def theory : Theory where
  constType c := X.constants.lookup c
  body _ := none
  rule r := ∃ e ∈ X.equations, r = ⟨e.2.1, e.2.2⟩

/-- **The text is in order**: no constant is declared twice, the types are closed terms, the sides of an equation have
no other indices than its unknowns, and all constants that occur are declared. -/
structure Proper : Prop where
  distinct : X.declared.Nodup
  types : ∀ d ∈ X.constants, LF.WellScoped 0 d.2 ∧ Over (· ∈ X.declared) d.2
  equations : ∀ e ∈ X.equations, (LF.WellScoped e.1.length e.2.1 ∧ LF.WellScoped e.1.length e.2.2) ∧
    Over (· ∈ X.declared) e.2.1 ∧ Over (· ∈ X.declared) e.2.2

/-- The text without its `i`-th equation. -/
def without (X : Text) (i : Nat) : Text := { X with equations := X.equations.eraseIdx i }

theorem Proper.without {X : Text} (proper : X.Proper) (i : Nat) : (X.without i).Proper :=
  ⟨proper.distinct, proper.types, fun e mem => proper.equations e (List.mem_of_mem_eraseIdx mem)⟩

/-- The test whether all constants of a term are in the list. -/
def overTest (cs : List String) : LF.Term → Bool
  | .var _ => true
  | .con c => cs.contains c
  | .srt _ => true
  | .pi A B => overTest cs A && overTest cs B
  | .lam A t => overTest cs A && overTest cs t
  | .app f a => overTest cs f && overTest cs a

theorem over_of_test {cs : List String} : ∀ {t : LF.Term}, overTest cs t = true → Over (· ∈ cs) t
  | .var _, _ => trivial
  | .con _, h => List.contains_iff_mem.mp h
  | .srt _, _ => trivial
  | .pi _ _, h => ⟨over_of_test (Bool.and_eq_true_iff.mp h).1, over_of_test (Bool.and_eq_true_iff.mp h).2⟩
  | .lam _ _, h => ⟨over_of_test (Bool.and_eq_true_iff.mp h).1, over_of_test (Bool.and_eq_true_iff.mp h).2⟩
  | .app _ _, h => ⟨over_of_test (Bool.and_eq_true_iff.mp h).1, over_of_test (Bool.and_eq_true_iff.mp h).2⟩

/-- The test whether a text is in order. -/
def test : Bool :=
  decide X.declared.Nodup && X.constants.all (fun d => wellScopedTest 0 d.2 && overTest X.declared d.2) &&
    X.equations.all fun e => (wellScopedTest e.1.length e.2.1 && wellScopedTest e.1.length e.2.2) &&
      (overTest X.declared e.2.1 && overTest X.declared e.2.2)

/-- The test is sound. -/
theorem proper_of_test {X : Text} (passed : X.test = true) : X.Proper := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at passed
  obtain ⟨⟨distinct, types⟩, equations⟩ := passed
  exact ⟨distinct, fun d mem => ⟨wellScoped_of_test _ _ (types d mem).1, over_of_test (types d mem).2⟩,
    fun e mem => ⟨⟨wellScoped_of_test _ _ (equations e mem).1.1, wellScoped_of_test _ _ (equations e mem).1.2⟩,
      over_of_test (equations e mem).2.1, over_of_test (equations e mem).2.2⟩⟩
end Text

/-! ## Its inferences on the page -/

section
variable (cs) (rules : List (Scheme H ParametricDecode.Rule))

/-- The page of a theory: the operations of the logic and the constants, and the judgment of the logic. -/
abbrev page : Declarations H := otherPage DeduktiLogicSource.signature (constructors cs) rules

/-- The scope of an inference: its unknowns are expressions, used without arguments. -/
def scope (xs : List String) : ParametricSource.Environment (page cs rules) (Parameter []) :=
  ⟨xs.map fun x => (x, expr), [], xs.map fun x => (x, ⟨[], [], List.suffix_rfl⟩)⟩

variable {cs rules}

theorem unknown_arity {xs : List String} (n : (frame (scope cs rules xs)).Names) :
    (frame (scope cs rules xs)).arity n = ([], expr) := by
  have sorted : ((scope cs rules xs).context.get n).2 = expr := by
    obtain ⟨x, _, same⟩ := List.mem_map.mp (List.get_mem (scope cs rules xs).context n)
    exact congrArg Prod.snd same.symm
  have plain : ((((scope cs rules xs).captures.lookup ((scope cs rules xs).context.get n).1)).map
      ImplicitArguments.Telescope.parameters).getD [] = [] := by
    cases found : (scope cs rules xs).captures.lookup ((scope cs rules xs).context.get n).1 with
    | none => rfl
    | some c =>
      obtain ⟨x, _, same⟩ := List.mem_map.mp (List.lookup_eq_some_iff.mp found |>.choose_spec.choose_spec.1 ▸
        List.mem_append_right _ List.mem_cons_self)
      cases same
      rfl
  exact (ParametricSource.whole_value (E := scope cs rules xs) (x := ((scope cs rules xs).context.get n).1)
    (t := ((scope cs rules xs).context.get n).2) rfl plain).trans (congrArg (Prod.mk []) sorted)

/-- The unknown with an index. The last one has the index 0. -/
def unknown (xs : List String) {Γ : List (Ty H (Parameter []))} : Choice (frame (scope cs rules xs)) Γ := fun i =>
  if h : i < xs.length then
    nullary (F := frame (scope cs rules xs)) (⟨xs.length - 1 - i, by simp only [scope, List.length_map]; omega⟩)
      (unknown_arity _)
  else sort type

variable (rules)

/-- In a proper text only the declared constants occur, so this expression is never used. -/
def none' {F : Frame (Constructor.signature (Terms cs) U)} : Others F := fun _ _ => sort type

/-- An inference of the logic on the page of the theory. -/
def logicReading (r : Reading DeduktiLogicSource.signature) : Reading (page cs rules) := Operations.reading operations r

/-- The inference for an equation. It has no premises. -/
def equationReading (e : List String × LF.Term × LF.Term) : Reading (page cs rules) :=
  .mk [] (scope cs rules e.1) ([], written (encode none' (unknown e.1) e.2.1) (encode none' (unknown e.1) e.2.2))

/-- The inference for the type of a constant. It has no premises. -/
def typeReading (d : String × LF.Term) : Reading (page cs rules) :=
  .mk [] (scope cs rules []) ([], typed (encode none' (fun _ => sort type) (.con d.1))
    (encode none' (fun _ => sort type) d.2))
end

/-- **The inferences on the page of the theory**: those of the logic, one for each equation, and one for the type of
each constant. -/
def Text.inferences (X : Text) (rules : List (Scheme H ParametricDecode.Rule)) :
    List (Reading (page X.declared rules)) :=
  DeduktiLogicSource.inferences.map (logicReading rules) ++ X.equations.map (equationReading rules) ++
    X.constants.map (typeReading rules)

/-! ## A text at chosen terms -/

section
variable {F : Frame (Constructor.signature (Terms cs) U)} {B : Frame (Constructor.signature (Terms cs) V)}
  (σ : U → Ty H V) {Ω : List (Ty H V)}
  (θ : OpenAssignment ((SortInstantiation.change (Terms cs) Judged σ).frame F).arity B.arity Ω)
  {Γ : List (Ty H U)} {Ξ Δ : List (Ty H V)} (ν : VarMap (Ty.subst σ) Γ Ξ)
  (ρ : Sub (ParameterTerms (Terms cs) B) Ω Δ) (κ : Sub (ParameterTerms (Terms cs) B) Ξ Δ)

/-- **A term of a text at chosen sorts and terms.** -/
def value {s : Ty H U} (t : T F Γ s) : T B Δ (s.subst σ) :=
  act θ ρ κ (mapTerm ((Constructor.change (Terms cs) σ).withFamily F.arity) ν t)

/-- Below a binder, what was written outside has the value from outside. -/
theorem value_weaken (c : Ty H U) {s : Ty H U} (t : T F Γ s) :
    value σ θ (liftVarMap (Ty.subst σ) ν [c]) (weakenSub (S := ParameterTerms (Terms cs) B) [c.subst σ] ρ)
        (liftSub κ [c.subst σ]) (weaken (S := ParameterTerms (Terms cs) F) (t := c) t) =
      weaken (S := ParameterTerms (Terms cs) B) (t := c.subst σ) (value σ θ ν ρ κ t) := by
  let change := (Constructor.change (Terms cs) σ).withFamily F.arity
  have moved : mapTerm change (liftVarMap (Ty.subst σ) ν [c]) (weaken (S := ParameterTerms (Terms cs) F) (t := c) t) =
      rename (S := ContextualFamily.signature (Constructor.signature (Terms cs) V)
        ((Constructor.change (Terms cs) σ).toDerived.mapDeclaration F.arity)) (Δ := c.subst σ :: Ξ)
          (fun _ y => .succ y) (mapTerm change ν t) := by
    refine (mapTerm_rename change _ _ t).trans (Eq.trans ?_ (rename_mapTerm change ν (fun _ y => .succ y) t).symm)
    rfl
  exact (congrArg (act θ _ _) moved).trans ((act_rename θ _ _ (fun _ y => .succ y) (mapTerm change ν t)).trans
    (rename_act θ ρ κ (fun _ y => .succ y) (mapTerm change ν t)).symm)
end

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.Theories
