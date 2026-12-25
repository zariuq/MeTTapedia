module

public import Mettapedia.Languages.Lean.Spec.Expr
public import Mettapedia.Languages.Lean.Spec.LevelControls
public import Mettapedia.Languages.Lean.Spec.LevelEquality
public import Mettapedia.Languages.Lean.Spec.LevelInferences
public import Mettapedia.Languages.Lean.Spec.KernelLevelControls
public import Mettapedia.Languages.Lean.Spec.Telescope
public import Mettapedia.Languages.Lean.Spec.Env
public import Mettapedia.Languages.Lean.Spec.InductDecl
public import Mettapedia.Languages.Lean.Spec.Inductive
public import Mettapedia.Languages.Lean.Spec.TypedDefEq
public import Mettapedia.Languages.Lean.Spec.Metatheory
public import Mettapedia.Languages.Lean.Spec.Correspondence
public import Mettapedia.Languages.Lean.Spec.Invariants
public import Mettapedia.Languages.Lean.Spec.TelescopeBeta
public import Mettapedia.Languages.Lean.Spec.LevelScope
public import Mettapedia.Languages.Lean.Spec.ProjectionControls
public import Mettapedia.Languages.Lean.Spec.Literals
public import Mettapedia.Languages.Lean.Spec.NatLitArith
public import Mettapedia.Languages.Lean.Spec.Admission
public import Mettapedia.Languages.Lean.Spec.AdmissionBlocks
public import Mettapedia.Languages.Lean.Spec.AdmissionIota
public import Mettapedia.Languages.Lean.Spec.AdmissionErasure
public import Mettapedia.Languages.Lean.Spec.AdmissionControls
public import Mettapedia.Languages.Lean.Spec.BlockImage
public import Mettapedia.Languages.Lean.Spec.Infer
public import Mettapedia.Languages.Lean.Spec.InferControls
public import Mettapedia.Languages.Lean.Spec.Res
public import Mettapedia.Languages.Lean.Spec.BlockClaims
public import Mettapedia.Languages.Lean.Spec.BlockCheck
public import Mettapedia.Languages.Lean.Spec.BlockCheckControls
public import Mettapedia.Languages.Lean.Spec.VecControls
public import Mettapedia.Languages.Lean.Spec.Check
public import Mettapedia.Languages.Lean.Spec.CheckControls
public import Mettapedia.Languages.Lean.Spec.ProofComparison
public import Mettapedia.Languages.Lean.Spec.CheckDecl
public import Mettapedia.Languages.Lean.Spec.CheckDeclControls
public import Mettapedia.Languages.Lean.Spec.SafeFragment
public import Mettapedia.Languages.Lean.Spec.EnvironmentViews
public import Mettapedia.Languages.Lean.Spec.SafetyControls
public import Mettapedia.Languages.Lean.Spec.AdmissionTransport
public import Mettapedia.Languages.Lean.Spec.ConstantRenaming
public import Mettapedia.Languages.Lean.Spec.FiniteReplay
public import Mettapedia.Languages.Lean.Spec.ContainersControls
public import Mettapedia.Languages.Lean.Spec.LiteralAdmission
public import Mettapedia.Languages.Lean.Spec.LiteralAdmissionControls
public import Mettapedia.Languages.Lean.Spec.LiteralIterationControls
public import Mettapedia.Languages.Lean.Spec.NestedKeys
public import Mettapedia.Languages.Lean.Spec.NestedRefusals
public import Mettapedia.Languages.Lean.Spec.NestedSeparation
public import Mettapedia.Languages.Lean.Spec.NestedRealizationControls
public import Mettapedia.Languages.Lean.Spec.NestedListPolynomial

/-!
# Lean's typed specification

Lean's logic, as one typed definitional-equality judgment over the kernel's expressions, with its
metatheory and its correspondence to lean4lean's type theory.

The inductive extension is maintained by MeTTapedia. It supplies the block data over
`VExpr`, `VInductDecl.WF`, `VEnv.addInduct` and their proofs. Upstream lean4lean at
`23fd034` leaves those two operations unspecified. The results about blocks below compare
two representations of the extension.

* `Spec.Expr`: the kernel's expressions as its logic reads them (de Bruijn indices, lean4lean's
  `VLevel`, Lean's `Name` and `Literal`; `let`, literals and projections beside lean4lean's core
  `VExpr`, which embeds as `ofV`), their operations and the laws of those operations.
* `Spec.LevelControls`: universe-level order and equivalence, decided (the `imax` cases).
* `Spec.LevelEquality`: the equivalence decided by splitting on the parameters under an `imax` only, so
  that one maximum of many parameters is compared at once.
* `Spec.LevelInferences`: the same equality derived by fifteen inferences and the declared parameters. They
  derive exactly the equations that hold for all values of the parameters.
* `Spec.KernelLevel`: universe instantiation as Lean's kernel performs it (`mk_max`/`mk_imax` on
  changed nodes, unchanged sub-levels kept), level-equivalent to the structural one; used where
  generated declarations are compared exactly with the kernel's. `Spec.KernelLevelControls`: its
  cases, decided.
* `Spec.Telescope`: telescopes and application spines over `Spec.Expr` (iterated binders, the
  variables they bind, lifting, instantiation and substitution along them, the constants a term
  mentions), their readers, closedness, and their commutation with `ofV`.
* `Spec.TelescopeBeta`: substitution of several terms at once, and a function applied to all of its
  arguments, each typed below the earlier ones. `Spec.LevelScope`: a judgment at more universe
  parameters, and at fewer if it mentions no other.
* `Spec.Env`: constants, environments, local contexts, the safety, axiom and projection
  policies, `Eq` as the kernel checks it, the quotient's declaration and computation rule, the
  canonical types of the standard axioms, and the reading of environments in lean4lean.
* `Spec.InductDecl`: inductive blocks over `Spec.Expr` (`InductDecl`), the extension's constructions
  over them (constants, computation and η rules), blocks over `VExpr` inside (`InductDecl.ofV`,
  erased back by `InductDecl.toV`), and the parts no construction reads (`InductDecl.strip`).
* `Spec.Inductive`: the block check over a judgment (`Block.WF`), on the specification's blocks,
  its behavior under the embedding (`Block.wf_ofV_iff`), and the records and
  equations a block generates (`Block.blockInfos`, `Block.blockEqns`).
* `Spec.TypedDefEq`: the judgment `TypedDefEq` (lean4lean's thirteen rules, unfoldings,
  equations, among them the quotient's computation rule once declared, and Lean's `let`,
  literals, projections and structure eta), its erasure to lean4lean, and the admission of
  declarations: inductive blocks checked over the judgment itself, and the quotient as one
  declaration.
* `Spec.Metatheory`: weakening, universe-level instantiation (and which projection policy is
  stable under it), substitution, closedness.
* `Spec.Correspondence`: the converse of the erasure, the equivalence of the core judgment with
  lean4lean's, and level-equivalent instantiation in well-formed environments.
* `Spec.Invariants`: monotonicity in the environment, and invariants about projections, safety
  and formation, with structure-eta controls.
* `Spec.ProjectionControls`: what the projection rule refuses: a field whose type is not formed,
  and a structure whose constructor's universe parameters differ in number from its type's.
* `Spec.Literals`: the Prelude hypothesis under which literals are typed, and its necessity.
* `Spec.NatLitArith`: arithmetic on natural-number literals as a derived rule: an operation the
  Prelude defines by structural recursion, whose defining equations are derivable, has the
  judgments `c (lit m) (lit n) ≡ v` for all literals, `v` the value Lean computes.
* `Spec.Admission`, `Spec.AdmissionBlocks`, `Spec.AdmissionIota`, `Spec.AdmissionErasure`: how
  declarations grow an environment: closedness, monotonicity and listed constructors, the exact
  installation of blocks and the refusal of forged records, iota equations read off recursor
  rules, the block check under erasure, the lean4lean erasure kept by
  admission, the quotient's declaration included, and the quotient's computation in every admitted
  environment that declares it; `Spec.AdmissionControls`: admitted declarations, among them the
  quotient after `Eq`, `propext` under the whitelist of the standard axioms, and blocks after
  definitions with no lean4lean erasure.
* `Spec.BlockImage`: literals in a block: where no construction reads them they pass the core
  check and change nothing the block installs; where the block installs them the core check
  refuses them; and a constructor type the kernel accepts with a literal in an index.
* `Spec.Infer`: type inference, sound for the judgment, with names and terms compared by
  structural recursion so that the kernel computes it on concrete environments;
  `Spec.InferControls`: types inferred in admitted environments, and refusals.
* `Spec.BlockClaims`, `Spec.BlockCheck`: the claims a block's check rests on, which establish the
  check when they hold, and the block check decided by inference, which admits the block;
  `Spec.BlockCheckControls`: `Bool`, `Nat` and `Eq` admitted by the decision, and refused blocks.
* `Spec.VecControls`: `Vec` as Lean elaborates it, whose indices hold literals: admitted with the
  extensions, refused without them, and refused by the check by inference, which does not
  convert.
* `Spec.Check`: a typed conversion checker: comparison, weak-head reduction (beta, `let`,
  unfolding, computation rules with the kernel's treatment of major premises, projections,
  arithmetic on literals) and type inference, each answer a derivation of the judgment, and the
  block check over it, which admits the block; `Spec.CheckControls`: conversions it establishes,
  refusals at every fuel, refused and forged blocks, and `Vec` admitted.
* `Spec.CheckDecl`: a declaration (axiom, definition, theorem, opaque, the quotient, an inductive
  block, a block of mutual `partial` or `unsafe` definitions) checked, and admitted when the
  check accepts it (`checkDecl_sound`); a list of declarations checked in order, which extends
  the environment (`checkDecls_sound`); `Spec.CheckDeclControls`: two small preludes admitted,
  the standard axioms among them, and a refusal of each kind.
* `Spec.SafeFragment`: what a safe declaration derives depends only on the safe part of the
  environment: in every admitted environment the safe part is closed, and unsafe and partial
  declarations change no safe derivation; a derivation at `safe` is one at every safety, also
  once a block is declared; `Spec.SafetyControls`: the recursive core of a definition, `partial`,
  admitted as a block of one, refused received alone, and refused in a safe declaration.
* `Spec.EnvironmentViews`: environments with hidden values. A judgment depends only on what it was
  shown; hiding the proofs of checked theorems changes no judgment, and theorems can be checked in
  any order.
* `Spec.AdmissionTransport` carries a theorem or safe definition to a new environment
  that preserves its dependencies and has a fresh destination name.
* `Spec.LiteralAdmission` checks the defining equations of a natural number operation
  with arithmetic disabled. Its family then applies under extension, weakening and
  level substitution. `Spec.LiteralAdmissionControls` includes a definition with
  the correct name and type but a different result.
* `Spec.LiteralIteration` checks a recursive equation, a finite sequence of
  values and a final fixed point. They give a conversion at every iteration
  count for the specified input. `Spec.LiteralIterationControls` distinguishes
  an omitted value, a missing fixed point and exhausted search.
* `Spec.NestedAdmission` computes a nested declaration's ordinary mutual block from the
  source and the previously checked containers. It checks the public applications,
  restores the names and recursors and determines the ordered computation equations.
  `Spec.ContainersControls`, `Spec.NestedKeys`, `Spec.NestedRefusals` and
  `Spec.NestedSeparation` address container identity, scope and nonuniform parameters.
* `Spec.NestedPolynomial` tracks recursive positions through restoration.
  `Spec.NestedListPolynomial` relates the list-valued fragment to the polynomial
  expansion and its fold.
-/

@[expose] public section
