module

public import Mettapedia.Languages.MM0.ScopedParameters

/-!
# Relational rules on scoped terms

The endpoints are λx.λy.x and λx.λy.y. An edge through the identity
gives a path between them. The rules can see equality of whole objects.
They cannot inspect the constructors of those objects. The second
translation includes the abstractions in the public MM0 statement.
Changing one occurrence of the middle term preserves the quotient
question but can rule out every literal proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.RelationalPresentation.Controls

open Mettapedia.OSLF.Binding (Signature Term)
open Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps (DerivFrom)
open Kernel

/-- Two variables of the same sort are bound in the first argument,
none in the second, and a different sort in the third. -/
theorem local_scopes :
    (GSLTCompilation.constructor id [([0,0],1), ([],0), ([1],0)] 0).arguments =
      [.bound 0, .bound 0, .bound 1,
       .regular 1 {0,1}, .regular 0 ∅, .regular 0 {2}] := by
  decide +kernel

/-- A field cannot acquire its own position as a dependency. -/
theorem invalid_dependency :
    TermDecl.check (fun _ => some {})
      ⟨[.bound 0, .regular 0 {1}],0,∅⟩ = false := by
  decide +kernel

abbrev binary (_ : Fin 2) := 2

def edge {A : Type} (x y : A) : Atom binary A := ⟨0, ![x,y]⟩
def path {A : Type} (x y : A) : Atom binary A := ⟨1, ![x,y]⟩

def one : Clause binary := ⟨2,[edge 0 1],path 0 1⟩
def extend : Clause binary := ⟨3,[path 0 1,edge 1 2],path 0 2⟩
def reach : Fin 2 → Clause binary := ![one,extend]

abbrev syntaxS : Signature where
  Srt := Unit
  Op _ := Unit
  arity _ := [([()],())]

abbrev frame : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames.Frame syntaxS :=
  ⟨Fin 0, Fin.elim0⟩
abbrev Expr := Object syntaxS () [] frame

def first : Expr :=
  .op (.inl ()) (.cons (.op (.inl ()) (.cons (.var (.succ .zero)) .nil)) .nil)
def middle : Expr := .op (.inl ()) (.cons (.var .zero) .nil)
def last : Expr :=
  .op (.inl ()) (.cons (.op (.inl ()) (.cons (.var .zero) .nil)) .nil)

def given := [edge first middle, edge middle last]

abbrev Proof (a : Atom binary Expr) :=
  DerivFrom (presentation (S := syntaxS) reach () []) frame (Citation (F := frame) given) (judgment (S := syntaxS) (F := frame) () [] a)

def firstEdge : Proof (edge first middle) := .prem ⟨⟨0,by decide⟩,⟨rfl⟩⟩
def secondEdge : Proof (edge middle last) := .prem ⟨⟨1,by decide⟩,⟨rfl⟩⟩

def start : Proof (path first middle) := by
  refine DerivFrom.rule (H := presentation (S := syntaxS) reach () []) (B := frame)
    (P := Citation given) (0 : Fin 2) (![first,middle] : Fin 2 → Expr) ?_
  exact Fin.cases firstEdge (fun i => Fin.elim0 i)

def two : Proof (path first last) := by
  refine DerivFrom.rule (H := presentation (S := syntaxS) reach () []) (B := frame)
    (P := Citation given) (1 : Fin 2) (![first,middle,last] : Fin 3 → Expr) ?_
  exact Fin.cases start (Fin.cases secondEdge (fun i => Fin.elim0 i))

def code : Expr → Fin 3 := number (given ++ [path first last])

abbrev V := canonical binary
abbrev T := V.compile reach

/-- Generate the library directly from the two GSLT sites. -/
def readTable? : Option Theory :=
  (readRules? (S := syntaxS) (ar := binary) (n := 2) () []
    (presentation (S := syntaxS) reach () []) (Equiv.refl (Fin 2))
    (fun i => (reach i).vars) (by intro i; rfl)).map V.compile

theorem readTable?_eq : readTable? = some T := by
  unfold readTable?
  rw [readRules?_presentation]
  rfl

/-- The head is a parameter but its two local variables have traded places.
Treating it as a bare parameter would lose a genuine substitution. -/
def permuted : Object syntaxS () [(),()] (parameters (S := syntaxS) () [(),()] 1) :=
  .op (.inr (.mk (0 : Fin 1))) (.cons (.var (.succ .zero)) (.cons (.var .zero) .nil))

theorem permuted_rejected :
    (readPattern? (S := syntaxS) () [(),()] (k := 1)
      (judgment (S := syntaxS) () [(),()] (F := parameters (S := syntaxS) () [(),()] 1)
        (edge permuted permuted))).isNone = true := by
  decide +kernel

def proof := emit reach V (V.publicParameters 2) code given two

def statement : TheoremDecl :=
  let named (a : Atom binary Expr) := V.encode (V.publicParameters 2) (a.map code)
  TheoremDecl.mk (V.formals 3) (given.map named) (named (path first last))

def checks (p : ProofWitness) (d : TheoremDecl) :=
  p.check T.termSignature T.definitionSignature T.theoremSignature d.arguments d.hypotheses d.conclusion

theorem transported : checks proof statement = true :=
  emit_accepted reach V (V.publicParameters 2) code given (path first last) two

/-- The same proof no longer checks if the inputs trade places. -/
theorem swapped : checks proof {statement with hypotheses := statement.hypotheses.reverse} = false := by
  decide +kernel

theorem separated : code first ≠ code last := by decide +kernel

/-- No proof from these hypotheses can run backwards, regardless of
the number of intermediate steps or of temporary MM0 variables. -/
theorem no_reverse :
    ¬ (V.encoding reach (V.publicParameters 2)).Checkable
      (given.map (Atom.map code)) ((path last first).map code) := by
  rw [V.checkable_iff reach _ (V.formals_wf _)]
  let M := fun a : Atom binary (Fin 3) => a.args 0 ≠ 2
  have closed : (theory reach (Fin 3)).Closed M := by
    rintro _ _ ⟨i,σ,rfl,rfl⟩ children
    have front : ∀ i, ∃ p ∈ (reach i).premises, p.args 0 = (reach i).conclusion.args 0 := by
      intro j
      refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun i => Fin.elim0 i) k) j
      · exact ⟨_,List.mem_cons_self,rfl⟩
      · exact ⟨_,List.mem_cons_self,rfl⟩
    obtain ⟨p,hp,e⟩ := front i
    have h := children (p.map σ) (List.mem_map.mpr ⟨p,hp,rfl⟩)
    change σ (p.args 0) ≠ 2 at h
    change σ ((reach i).conclusion.args 0) ≠ 2
    rwa [e] at h
  have base : ∀ p ∈ given.map (Atom.map code), M p := by
    simp only [given, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> unfold M <;> decide +kernel
  intro d
  exact (closed.contains base d) (by decide +kernel)

/-- The GSLT accepts the two-edge proof from its given hypotheses. -/
theorem reachable :
    (GSLTPresentability.instances (presentation (S := syntaxS) reach () []) frame).Derives
      (· ∈ given.map (judgment (S := syntaxS) (F := frame) () []))
      (judgment (S := syntaxS) (F := frame) () [] (path first last)) := by
  apply (GSLTPresentability.open_iff _ _ _).mpr
  exact ⟨two.mapPrem fun h => ⟨List.mem_map.mpr ⟨_,List.get_mem _ h.1,h.2.down⟩⟩⟩

/-- Schematic rules with hidden parameters can distinguish an empty
domain from a nonempty one, even for nullary judgments. -/
abbrev nullary (_ : Fin 1) := 0

def flag (A : Type) : Atom nullary A := ⟨0,Fin.elim0⟩

def hidden : Fin 1 → Clause nullary := fun _ => ⟨1,[],flag _⟩

theorem empty_domain : ¬ (theory hidden Empty).Holds (flag Empty) := by
  intro d
  refine Mettapedia.GSLT.InferenceTheory.Closed.contains (S := theory hidden Empty)
    (M := fun _ => False) ?_ (fun _ h => h) d
  rintro _ _ ⟨i,σ,_,_⟩ _
  exact (σ (0 : Fin 1)).elim

theorem inhabited_domain :
    ((canonical nullary).encoding hidden ((canonical nullary).publicParameters 0)).Checkable []
      (flag (Fin 1)) := by
  rw [Vocabulary.checkable_iff hidden _ _ (Vocabulary.formals_wf _ _)]
  refine .infer (ps := []) ⟨0,(fun _ => 0),?_,rfl⟩ (by simp)
  exact congrArg (Atom.mk 0) (Subsingleton.elim _ _)

/-! The public theorem has no parameters. Both axioms need an object,
and no constructor returns one. Two independently chosen temporary
objects can be identified, but omitting both makes a proof impossible. -/
namespace Witness

open GSLTPresentation GSLTCompilation

abbrev markArity : Fin 2 → Nat := ![1,0]

def mark {A : Type} (x : A) : Atom markArity A := ⟨0,fun _ => x⟩
def found (A : Type) : Atom markArity A := ⟨1,Fin.elim0⟩

def basis : Fin 2 → Clause markArity :=
  ![⟨1,[],mark 0⟩,⟨2,[mark 0,mark 1],found _⟩]

abbrev table := (canonical markArity).compile basis

def claim : TheoremDecl := ⟨[],[],(canonical markArity).atom (found _)⟩

def proof (i j : Nat) : ProofWitness :=
  .theoremApp 1 [.var i,.var j] [.theoremApp 0 [.var i] [],.theoremApp 0 [.var j] []]

def short : ProofWitness :=
  let ps := [found Preterm]
  Vocabulary.mapProof (recover ps (.var 0) ∘ number ps) (proof 0 1)

theorem two_names :
    (proof 0 1).check table.termSignature table.definitionSignature table.theoremSignature
      [.bound 0,.bound 0] [] claim.conclusion = true := by
  decide +kernel

theorem short_eq : short = proof 0 0 := rfl

theorem one_name :
    GSLTCompleteness.DummyAllowedVal table 0 ∧
    short.check table.termSignature table.definitionSignature table.theoremSignature
      [.bound 0] [] claim.conclusion = true := by
  refine ⟨⟨{},rfl,rfl,rfl⟩,?_⟩
  apply (canonical markArity).reuse_checks basis [] (found Preterm) (.var 0)
    (.var (binder := .bound 0) rfl) _ two_names
  simp only [List.mem_singleton]
  rintro a rfl i
  exact Fin.elim0 i

/-- Only the statement sort has constructors in this table. -/
theorem only_statements {e : Preterm} {c : Context} {s : Nat}
    (h : Preterm.HasType table.termSignature [] e c s) : s = 1 := by
  induction h with
  | var known => simp at known
  | @term i decl known =>
    obtain ⟨j,h⟩ := List.mem_ofFn.mp (list_lookup_mem known)
    have hd : (predicateNumbers markArity).entry ((predicateNumbers markArity).op.symm j) = decl :=
      congrArg Prod.snd h
    subst decl
    rfl
  | bound _ _ ih => exact ih
  | regular _ _ ih _ => exact ih

/-- Every last axiom application would need an object. -/
theorem zero_impossible (p : ProofWitness) :
    ¬ p.check table.termSignature table.definitionSignature table.theoremSignature
      [] [] claim.conclusion = true := by
  intro valid
  have d := ProofWitness.check_sound valid
  generalize claim.conclusion = t at d
  induction d using Kernel.Derives.rec
      (motive_2 := fun es _ => es = []) with
  | hypothesis h => cases h
  | @theoremApp i decl args inst hit step _ _ =>
    obtain ⟨j,h⟩ := List.mem_ofFn.mp (list_lookup_mem hit)
    have hd : (canonical markArity).axiomOf (basis j) = decl := congrArg Prod.snd h
    subst decl
    have form : ∃ rest, ((canonical markArity).axiomOf (basis j)).arguments = .regular 0 ∅ :: rest := by
      fin_cases j <;> exact ⟨_,rfl⟩
    obtain ⟨rest,eq⟩ := form
    have fit := step.admissible.typed
    rw [eq] at fit
    cases fit with
    | cons h => cases h with
      | regular ty => exact Nat.zero_ne_one (only_statements ty)
  | conversion _ _ ih => exact ih
  | nil => rfl
  | cons _ _ ih _ => exact ih.elim

end Witness

section TwoSorts

/-- An annotation of an expression can be weakened along a supplied
order relation on labels. Only the second predicate takes two labels. -/
def weaken : Fin 1 → Clause binary := fun _ =>
  ⟨3,[edge 0 1,path 1 2],edge 0 2⟩

abbrev slot (h : Fin 2) (k : Fin (binary h)) := h == 1 || k.val == 1
abbrev labels (i : Fin 1) (k : Fin (weaken i).vars) := k.val != 0
abbrev domain (s : Bool) (x : Expr ⊕ Nat) := x.isRight = s

theorem compatible : Compatible weaken slot labels := by
  intro i
  change ∀ p ∈ ([edge 0 2,edge 0 1,path 1 2] : List (Atom binary (Fin 3))),
    ∀ k, slot p.head k = ((p.args k).val != 0)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  decide +kernel

theorem map_edge {A B : Type} (f : A → B) (x y : A) :
    (edge x y).map f = edge (f x) (f y) := by
  refine congrArg (Atom.mk (ar := binary) 0) (funext fun k => ?_)
  fin_cases k <;> rfl

theorem map_path {A B : Type} (f : A → B) (x y : A) :
    (path x y).map f = path (f x) (f y) := by
  refine congrArg (Atom.mk (ar := binary) 1) (funext fun k => ?_)
  fin_cases k <;> rfl

theorem sorted_weaken (t : Expr) (u v : Nat) :
    let xs := [edge (.inl t) (.inr u), path (.inr u) (.inr v)]
    let x := edge (Sum.inl t) (Sum.inr v)
    let ps := xs ++ [x]
    (V.encoding weaken (V.publicParameters (width ps))).Checkable
      (xs.map (Atom.map (number ps))) (x.map (number ps)) := by
  intro xs x ps
  have inhabited (i : Bool) : ∃ a, domain i a := by
    cases i
    · exact ⟨.inl t,rfl⟩
    · exact ⟨.inr u,rfl⟩
  have typed : ∀ p ∈ x :: xs, Sorted slot domain p := by
    intro p hp
    simp only [x, xs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> intro k <;> fin_cases k <;> rfl
  apply (sorted_checked weaken slot labels domain V compatible inhabited xs x typed (.inl t)).mpr
  refine .infer (ps := xs) ⟨0, (![.inl t,.inr u,.inr v] : Fin 3 → Expr ⊕ Nat), ?_, ?_, ?_⟩
    (fun p h => .hyp h)
  · intro k
    change Fin 3 at k
    fin_cases k <;> rfl
  · exact map_edge _ _ _
  · simp only [weaken, List.map_cons, List.map_nil, map_edge, map_path]
    rfl

/-- The first variable is declared to be a label yet used as an expression.
Ignoring this conflict would certify a well-sorted, underivable claim. -/
def conflict : Fin 1 → Clause binary := fun _ => ⟨2,[],edge 0 1⟩

theorem conflict_detected : ¬ Compatible conflict slot (fun _ _ => true) := by
  intro h
  have bad := h 0 _ List.mem_cons_self 0
  contradiction

theorem conflict_changes_answer (t : Expr) (u : Nat) :
    let x := edge (Sum.inl t) (Sum.inr u)
    Sorted slot domain x ∧ (theory conflict (Expr ⊕ Nat)).Holds x ∧
      ¬ (sortedTheory conflict (fun _ _ => true) domain).Holds x := by
  intro x
  refine ⟨?_,?_,?_⟩
  · intro k
    fin_cases k <;> rfl
  · refine .infer (ps := []) ⟨0, (![.inl t,.inr u] : Fin 2 → Expr ⊕ Nat), ?_, rfl⟩ (by simp)
    exact map_edge _ _ _
  · intro d
    have closed : (sortedTheory conflict (fun _ _ => true) domain).Closed
        (fun p => domain true (p.args 0)) := by
      rintro _ _ ⟨i,σ,h,rfl,rfl⟩ _
      exact h (0 : Fin 2)
    have bad : false = true := closed.contains (Γ := fun _ => False) (fun _ h => h.elim) d
    contradiction

end TwoSorts

namespace Scoped

open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open GSLTCompilation

/-- There is one object sort and one operation, abstraction.
No schematic variables occur in the ambient frame. -/
def numbers : Numbering (signature syntaxS frame.arity) where
  sorts := 1
  symbols := 1
  sort := { toFun := fun _ => 0, invFun := fun _ => ()
            left_inv := fun _ => rfl, right_inv := fun _ => Subsingleton.elim _ _ }
  op := {
    toFun := fun _ => 0
    invFun := fun _ => ⟨(),.inl ()⟩
    left_inv := by
      rintro ⟨s,o⟩
      cases o with
      | inl a => rfl
      | inr o => exact Fin.elim0 (Mettapedia.OSLF.Binding.ContextualFamily.Operator.key
          (S := syntaxS) (declaration := frame.arity) o)
    right_inv := fun _ => Subsingleton.elim _ _ }

abbrev vocab := ScopedParameters.vocabulary binary numbers ()
abbrev table := vocab.compile reach

def generated : Option Theory :=
  (readRules? (S := syntaxS) (ar := binary) (n := 2) () []
    (presentation (S := syntaxS) reach () []) (Equiv.refl (Fin 2))
    (fun i => (reach i).vars) (by intro i; rfl)).map vocab.compile

theorem generated_eq : generated = some table := by
  unfold generated
  rw [readRules?_presentation]
  rfl

def claim := ScopedParameters.statement binary numbers () first given (path first last)
def witness := ScopedParameters.translate (F := frame) numbers reach first given (path first last) two

theorem statement_typed :
    TheoremDecl.check table.sortSignature table.termSignature claim = true :=
  ScopedParameters.statement_checked binary numbers () first given (path first last)

theorem read_all :
    (claim.hypotheses ++ [claim.conclusion]).mapM (ScopedParameters.readAtom binary numbers () []) =
      some (given ++ [path first last]) :=
  ScopedParameters.statement_read binary numbers () first given (path first last)

theorem accepted :
    witness.check table.termSignature table.definitionSignature table.theoremSignature
      claim.arguments claim.hypotheses claim.conclusion = true :=
  ScopedParameters.translate_accepted (F := frame) numbers reach first given (path first last) two

/-- Even extra temporary variables cannot give a proof of the reversed path. -/
def backwards := ScopedParameters.statement binary numbers () first given (path last first)

theorem no_reverse :
    ¬ ∃ (ds : List Nat) (pf : ProofWitness),
        (∀ i ∈ ds, GSLTCompleteness.DummyAllowedVal table i) ∧
        pf.check table.termSignature table.definitionSignature table.theoremSignature
          (backwards.arguments ++ ds.map Binder.bound) backwards.hypotheses backwards.conclusion = true := by
  intro valid
  apply Controls.no_reverse
  have source := (ScopedParameters.derivable_iff (F := frame) numbers reach first
    given (path last first)).mpr valid
  rw [V.checkable_iff reach _ (V.formals_wf 3)]
  exact reindex_derives reach code ((open_instances_iff (F := frame) reach () [] given (path last first)).mp source)

def abstraction (x : Nat) (body : Preterm) := Preterm.app (.app (.term 0) (.var x)) body

/-- Reusing the outer variable and using the nearer variable have
distinct readings. A reference to a third variable escapes. -/
theorem scope_control :
    let read := ScopedParameters.recoverTerm binary numbers () []
    read (abstraction 0 (abstraction 1 (.var 0))) = some first ∧
    read (abstraction 3 (abstraction 4 (.var 4))) = some last ∧
    read (abstraction 0 (abstraction 1 (.var 2))) = none := by
  decide +kernel

/-- The same slot is a free variable in one term and absent from
the other. The declared local binder has a different slot. -/
theorem open_control :
    let read := ScopedParameters.recoverTerm binary numbers () [()]
    read (abstraction 1 (.var 0)) = some (.op (.inl ()) (.cons (.var (.succ .zero)) .nil)) ∧
    read (abstraction 1 (.var 1)) = some (.op (.inl ()) (.cons (.var .zero) .nil)) := by
  decide +kernel

/-- Reading the concrete lambda terms back as vertices recovers the
same proof used by the set interpretations. -/
def asVertices : ProofWitness :=
  let P := ScopedParameters.values binary numbers () (given ++ [path first last]) first
  Vocabulary.mapProof ((V.publicParameters 2).write ∘ id ∘ P.read) witness

theorem asVertices_eq : asVertices = proof := by
  let P := ScopedParameters.values binary numbers () (given ++ [path first last]) first
  exact mapProof_emit (F := frame) reach vocab P code given (V.publicParameters 2) id two

theorem vertex_check : checks asVertices statement = true :=
  asVertices_eq.symm ▸ transported

/-- The three distinct public objects require just two name slots.
The same slot may occur in multiple independent arguments. -/
theorem public_slots : claim.arguments = [.bound 1,.bound 1] := by
  decide +kernel

abbrev twoSorts : Signature where
  Srt := Fin 2
  Op _ := Fin 2
  arity s := [([s],s)]

def twoNumbers : Numbering twoSorts where
  sorts := 2
  symbols := 4
  sort := Equiv.refl _
  op := (Equiv.sigmaEquivProd (Fin 2) (Fin 2)).trans finProdFinEquiv

def project (s : Fin 2) : Term twoSorts [] 0 :=
  .op s (.cons (.var .zero) .nil)

/-- A local of one sort cannot serve as a local of the other. The
first term gets a new slot when the existing one has the wrong sort. -/
theorem incompatible_slots :
    let batch := ScopedParameters.batch twoNumbers (fun _ => false) [] ![project 0, project 1]
    batch.bound = [1,0] ∧
    ScopedParameters.read twoNumbers (fun _ => false) [] [] 0 (batch.terms 0) = some (project 0) ∧
    ScopedParameters.read twoNumbers (fun _ => false) [] [] 0 (batch.terms 1) = some (project 1) := by
  decide +kernel

section Renaming

open GSLTCompleteness GSLTPresentation

def outer := abstraction 0 (abstraction 1 (.var 0))
def inner := abstraction 0 (abstraction 1 (.var 1))
def ident (i : Nat) := abstraction i (.var i)
def names : Context := [.bound 1,.bound 1]

/-- The two edges meet up to renaming. Only their middle terms differ. -/
def splitEdges := [edge outer (ident 0), edge (ident 1) inner]
def splitClaim : TheoremDecl :=
  TheoremDecl.mk names (splitEdges.map vocab.atom) (vocab.atom (path outer inner))

theorem split_typed :
    TheoremDecl.check table.sortSignature table.termSignature splitClaim = true := by
  decide +kernel

/-- The scoped reader forgets only the spelling of this bound variable. -/
theorem middle_alpha :
    AlphaEq table names (vocab.atom (edge (ident 1) inner)) (vocab.atom (edge (ident 0) inner)) := by
  have wf := vocab.table_checked reach
  have hc : Context.WellFormed table.sortSignature names :=
    ((TheoremDecl.check_iff ..).mp split_typed).context
  obtain ⟨Δ,env,B,reg,_,frame,rc⟩ := ctxReading_of_wf (T := table) hc
  let s : MM0Sort table := ⟨0,by decide⟩
  have typed (n : Nat) (hn : n < 2) :
      Preterm.HasType table.termSignature names (vocab.atom (edge (ident n) inner)) [] 0 := by
    apply (Preterm.infer_eq_some_iff ..).mp
    interval_cases n <;> decide +kernel
  obtain ⟨ms,t,hms,reads⟩ := ReadsTerm.of_hasType wf hc rc (typed 1 (by decide))
  have same : readTermAt reg env ms (vocab.atom (edge (ident 1) inner)) =
      readTermAt reg env ms (vocab.atom (edge (ident 0) inner)) := by
    have e : ms = s := Subtype.ext hms
    subst ms
    rfl
  refine (alphaEq_iff_readTerm_eq wf hc rc (regBijective_of_ctxRegularFrame frame)
    (typed 1 (by decide)) (typed 0 (by decide))).mpr ⟨ms,t,reads,?_⟩
  apply (readTermAt_eq_some_iff ..).mp
  rw [← same]
  exact (readTermAt_eq_some_iff ..).mpr reads

/-- The two premises are read as the original pair of edges, with
one public spelling of the identity on the way back. -/
theorem split_normalization :
    GSLTQuotient.Modulo table names splitClaim.hypotheses splitClaim.conclusion ↔
      ∃ (ds : List Nat) (pf : ProofWitness),
        (∀ i ∈ ds, DummyAllowedVal table i) ∧
        pf.check table.termSignature table.definitionSignature table.theoremSignature
          (claim.arguments ++ ds.map Binder.bound) claim.hypotheses claim.conclusion = true := by
  let P := ScopedParameters.values binary numbers () (given ++ [path first last]) first
  let norm (a : Atom binary Preterm) := vocab.encode P (a.map P.read)
  have forms :
      norm (path outer inner) = vocab.atom (path outer inner) ∧
      norm (edge outer (ident 0)) = vocab.atom (edge outer (ident 0)) ∧
      norm (edge (ident 1) inner) = vocab.atom (edge (ident 0) inner) := by
    unfold norm P
    decide +kernel
  have chosen : ∀ a ∈ path outer inner :: splitEdges,
      GSLTQuotient.read table (claim.arguments,vocab.atom a) =
      GSLTQuotient.read table (claim.arguments,norm a) := by
    rw [public_slots]
    simp only [splitEdges,List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl|rfl|rfl)
    · rw [forms.1]
    · rw [forms.2.1]
    · rw [forms.2.2]
      exact Quot.sound ⟨rfl,middle_alpha⟩
  have selected : vocab.normalize P splitEdges (path outer inner) = claim := by
    unfold P
    decide +kernel
  have jump := vocab.normalized_check reach P
    (ScopedParameters.values_stable binary numbers () (given ++ [path first last]) first reach)
    ((TheoremDecl.check_iff ..).mp statement_typed).context splitEdges (path outer inner) chosen
  dsimp only at jump
  rw [selected] at jump
  exact jump

theorem split_modulo :
    GSLTQuotient.Modulo table names splitClaim.hypotheses splitClaim.conclusion :=
  split_normalization.mpr ⟨[],witness,by simp,by simpa using accepted⟩

/-- Distinguishing the two spellings keeps the edges in different
components. This excludes every literal proof, even with extra slots. -/
theorem split_not_literal :
    ¬ ∃ (ds : List Nat) (pf : ProofWitness),
      (∀ i ∈ ds, DummyAllowedVal table i) ∧
      pf.check table.termSignature table.definitionSignature table.theoremSignature
        (names ++ ds.map Binder.bound) splitClaim.hypotheses splitClaim.conclusion = true := by
  rintro ⟨ds,pf,_,valid⟩
  let side (p : Preterm) : Fin 2 := if p = outer ∨ p = ident 0 then 0 else 1
  have ok := reindex_derives reach side (vocab.raw_consequence reach (xs := splitEdges)
    (x := path outer inner) valid)
  let M := fun x : Atom binary (Fin 2) => x.args 0 = x.args 1
  have closed : (theory reach (Fin 2)).Closed M := by
    rintro _ _ ⟨i,σ,rfl,rfl⟩ children
    fin_cases i
    · exact children ((edge (0 : Fin 2) 1).map σ) List.mem_cons_self
    · let u : Fin 3 → Fin 2 := σ
      have h : u 0 = u 1 := children ((path (0 : Fin 3) 1).map u) List.mem_cons_self
      have k : u 1 = u 2 := children ((edge (1 : Fin 3) 2).map u)
        (List.mem_cons_of_mem _ List.mem_cons_self)
      exact h.trans k
  have base : ∀ p ∈ splitEdges.map (Atom.map side), M p := by
    simp only [splitEdges,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl | rfl) <;> unfold M side <;> decide +kernel
  have bad : (0 : Fin 2) = 1 := closed.contains base ok
  exact absurd bad (by decide)

/-- Renaming both occurrences to the same spelling restores the
literal join. Transport the arguments in the existing witness. -/
def consistent : TheoremDecl :=
  TheoremDecl.mk names ([edge outer (ident 1), edge (ident 1) inner].map vocab.atom)
    (vocab.atom (path outer inner))

def renamed : ProofWitness :=
  Vocabulary.mapProof (fun p => if p = ident 0 then ident 1 else p) witness

theorem consistent_check :
    renamed.check table.termSignature table.definitionSignature table.theoremSignature
      names consistent.hypotheses consistent.conclusion = true := by
  decide +kernel

end Renaming

end Scoped

end Mettapedia.Languages.MM0.RelationalPresentation.Controls
