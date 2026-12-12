module

public import Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.Exact

/-!
# Independent closed numeric application packages

The inference evidence uses the source package judgment, its actual ordered
declarations, freshening contract and argument-matching matrix. It contains
no executable reader equality. Direct expression annotations are explicitly
excluded; this does not identify internal inference with public get-type.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.Exact.ClosedNumeric

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def numberArrow (arity : Nat) (range : String) : Atom :=
  .expression (.symbol "->" :: (List.replicate arity (.symbol "Number") ++ [.symbol range]))

def arrow (range : String) : Atom := numberArrow 2 range

def callAtoms (head : String) (left right : Atom) : Atom :=
  .expression [.symbol head, left, right]

def call (head : String) (left right : Int) : Atom :=
  callAtoms head (.grounded (.int left)) (.grounded (.int right))

theorem number_match : CorePlusR2TypePresentationMatchRel [] (.symbol "Number") (.symbol "Number") [] :=
  .reduced (by decide) (by decide) (by decide) (by decide)
    (.ordinary (by decide) (by decide) (by trivial) rfl rfl (.identical [] _))

theorem closed_variant (avoid : List String) (value : Atom) (closed : TypeSubst.typeVars value = []) :
    TypeCandidateAlphaVariantRel avoid value value := by
  exact ⟨id, Function.injective_id, (ScopeObservation.renameTypeVars_id value).symm, by simp [closed]⟩

/-- Compose what the written operands' packages say before running them.
Every child package comes from the same reached space. -/
theorem fromNumberOperands (space : Space) (head range : String) (operands : List Atom)
    (notState : head ≠ "StateValue")
    (declared : AnnotationTypesRel (.symbol head) space.atoms [numberArrow operands.length range])
    (unannotated : AnnotationTypesRel (.expression (.symbol head :: operands)) space.atoms [])
    (known : ∀ operand ∈ operands,
      RuntimeTypePackagesRel space operand [publishedPackage (.symbol "Number")]) :
    RuntimeTypePackagesRel space (.expression (.symbol head :: operands))
      [publishedPackage (.symbol range)] := by
  let declaredArrow := numberArrow operands.length range
  let types : List Atom := List.replicate operands.length (.symbol "Number")
  let column : List (List Atom) := List.replicate operands.length [.symbol "Number"]
  let packages : List (List TypePackage) :=
    List.replicate operands.length [publishedPackage (.symbol "Number")]
  let avoid := inferenceAvoidNames space (.expression (.symbol head :: operands))
    ([declaredArrow] ++ column.flatten)
  have cartesian (n : Nat) :
      orderedCartesian (List.replicate n [Atom.symbol "Number"]) = [List.replicate n (Atom.symbol "Number")] := by
    induction n with
    | zero => rfl
    | succ remaining ih => simp [List.replicate_succ, orderedCartesian, ih]
  have closedDomains (n : Nat) (suffix : List Atom) :
      TypeSubst.typeVarsList (List.replicate n (Atom.symbol "Number") ++ suffix) =
        TypeSubst.typeVarsList suffix := by
    induction n with
    | zero => rfl
    | succ remaining ih => simp [List.replicate_succ, TypeSubst.typeVarsList, TypeSubst.typeVars, ih]
  have sameNumber (n : Nat) :
      PresentationArgumentListMatchRel
        (List.replicate n (Atom.symbol "Number")) (List.replicate n (Atom.symbol "Number")) [] [] := by
    induction n with
    | zero => exact .nil []
    | succ remaining ih => exact .cons number_match ih
  have argumentVariants (n : Nat) (outside : List String) :
      ArgumentAlphaVariantsRel outside
        (List.replicate n (Atom.symbol "Number")) (List.replicate n (Atom.symbol "Number")) := by
    induction n generalizing outside with
    | zero => exact .nil _
    | succ remaining ih => exact .cons (closed_variant _ _ rfl) (ih _)
  have arrowClosed : TypeSubst.typeVars declaredArrow = [] := by
    simp [declaredArrow, numberArrow, TypeSubst.typeVars, TypeSubst.typeVarsList, closedDomains]
  have argumentReads (arguments : List Atom)
      (present : ∀ operand ∈ arguments,
        RuntimeTypePackagesRel space operand [publishedPackage (.symbol "Number")]) :
      List.Forall₂ (RuntimeTypePackagesRel space) arguments
        (List.replicate arguments.length [publishedPackage (.symbol "Number")]) := by
    induction arguments with
    | nil => exact .nil
    | cons argument rest ih =>
      refine .cons (present argument (by simp)) (ih ?_)
      intro operand member
      exact present operand (by simp [member])
  apply RuntimeTypePackagesRel.expressionInferred
    (operatorPackages := [publishedPackage declaredArrow]) (argumentPackageLists := packages)
    (rawArgumentLists := column) (rawOperators := [declaredArrow]) (avoid := avoid)
    (freshArgumentChoices := [types]) (freshOperators := [declaredArrow])
  · intro value
    exact Or.inl (by simpa using notState)
  · exact unannotated
  · exact .symbolKnown declared (by simp)
  · exact argumentReads operands known
  · simp [packages, column, observedTypes, publishedPackage, RuntimeTypePackage.published]
  · rfl
  · rfl
  · change List.Forall₂ (ArgumentAlphaVariantsRel avoid) (orderedCartesian
      (List.replicate operands.length [.symbol "Number"])) [types]
    rw [cartesian]
    exact .cons (argumentVariants _ _) .nil
  · exact .cons (closed_variant _ _ arrowClosed) .nil
  · simp [ApplicationPackageScopesSeparated, Freshness.FreshFamiliesSeparated,
      Freshness.AtomsAvoid, arrowClosed, TypeSubst.typeVarsList]
  · apply ApplicationPackageMatrixRel.singleton_success
    simpa [inferredPackage, publishedPackage, RuntimeTypePackage.published, TypeSubst.apply] using
      (ApplicationPackageSuccessRel.mk (operatorType := declaredArrow) (returnType := .symbol range)
        (expectedTypes := types) (actualTypes := types) (substitution := []) rfl (sameNumber operands.length))
  · simp

theorem binaryFromOperands (space : Space) (head range : String) (left right : Atom)
    (notState : head ≠ "StateValue")
    (declared : AnnotationTypesRel (.symbol head) space.atoms [arrow range])
    (unannotated : AnnotationTypesRel (callAtoms head left right) space.atoms [])
    (lhs : RuntimeTypePackagesRel space left [publishedPackage (.symbol "Number")])
    (rhs : RuntimeTypePackagesRel space right [publishedPackage (.symbol "Number")]) :
    RuntimeTypePackagesRel space (callAtoms head left right) [publishedPackage (.symbol range)] := by
  apply fromNumberOperands space head range [left, right] notState declared unannotated
  intro operand member
  simp at member
  rcases member with rfl | rfl
  · exact lhs
  · exact rhs

/-- One actual declared arrow on two integer operands earns exactly one
source inference package. -/
theorem binary (space : Space) (head range : String) (left right : Int)
    (notState : head ≠ "StateValue")
    (declared : AnnotationTypesRel (.symbol head) space.atoms [arrow range])
    (unannotated : AnnotationTypesRel (call head left right) space.atoms []) :
    RuntimeTypePackagesRel space (call head left right) [publishedPackage (.symbol range)] :=
  binaryFromOperands space head range (.grounded (.int left)) (.grounded (.int right))
    notState declared unannotated (.grounded (.int left)) (.grounded (.int right))

/-- Each application is checked against its written expression and the
reached declarations before operand evaluation. -/
inductive WrittenNumeric (space : Space) : Atom → Prop where
  | literal (number : Int) : WrittenNumeric space (.grounded (.int number))
  | application (head : String) (left right : Atom)
      (notState : head ≠ "StateValue")
      (declared : AnnotationTypesRel (.symbol head) space.atoms [arrow "Number"])
      (unannotated : AnnotationTypesRel (callAtoms head left right) space.atoms [])
      (lhs : WrittenNumeric space left) (rhs : WrittenNumeric space right) :
      WrittenNumeric space (callAtoms head left right)

theorem WrittenNumeric.packages {space : Space} {source : Atom}
    (written : WrittenNumeric space source) :
    RuntimeTypePackagesRel space source [publishedPackage (.symbol "Number")] := by
  induction written with
  | literal number => exact .grounded (.int number)
  | application head left right notState declared unannotated _ _ lhs rhs =>
    exact binaryFromOperands space head "Number" left right notState declared unannotated lhs rhs

theorem WrittenNumeric.rejects_symbol (space : Space) (name : String) :
    ¬ WrittenNumeric space (.symbol name) := by
  intro written
  cases written

def numericSpace : Space :=
  Space.ofList [.expression [.symbol ":", .symbol "+", arrow "Number"]]

def nestedAddition : Atom :=
  callAtoms "+" (call "+" 3 4) (.grounded (.int 5))

theorem nested_addition_written_packages :
    RuntimeTypePackagesRel numericSpace nestedAddition [publishedPackage (.symbol "Number")] := by
  have arrowDeclared : AnnotationTypesRel (.symbol "+") numericSpace.atoms [arrow "Number"] :=
    .hit .nil
  apply WrittenNumeric.packages
  refine .application "+" _ _ (by decide) arrowDeclared ?_ ?_ (.literal 5)
  · exact .skip (by simp [callAtoms, call]) .nil
  · exact .application "+" _ _ (by decide) arrowDeclared
      (.skip (by simp [callAtoms]) .nil) (.literal 3) (.literal 4)

theorem rejects_replaced_range {head : String} {arity : Nat} {atoms : List Atom}
    (current : AnnotationTypesRel (.symbol head) atoms [numberArrow arity "String"]) :
    ¬ AnnotationTypesRel (.symbol head) atoms [numberArrow arity "Number"] := by
  intro earlier
  have arrows := (List.cons.inj (AnnotationTypesRel.unique earlier current)).1
  have fields := Atom.expression.inj arrows
  have ranges : [Atom.symbol "Number"] = [.symbol "String"] :=
    List.append_cancel_left ((List.cons.inj fields).2)
  exact (by decide : ("Number" : String) ≠ "String")
    (Atom.symbol.inj (List.singleton_inj.mp ranges))

def numericFunctionSpace : Space :=
  Space.ofList [.expression [.symbol ":", .symbol "g", numberArrow 1 "Number"]]

def unary (operand : Atom) : Atom := .expression [.symbol "g", operand]

theorem nested_unary_written_packages :
    RuntimeTypePackagesRel numericFunctionSpace (unary (unary (.grounded (.int 2))))
      [publishedPackage (.symbol "Number")] := by
  have arrowDeclared : AnnotationTypesRel (.symbol "g") numericFunctionSpace.atoms
      [numberArrow 1 "Number"] := .hit .nil
  have transport (written : Atom)
      (known : RuntimeTypePackagesRel numericFunctionSpace written [publishedPackage (.symbol "Number")]) :
      RuntimeTypePackagesRel numericFunctionSpace (unary written) [publishedPackage (.symbol "Number")] := by
    apply fromNumberOperands numericFunctionSpace "g" "Number" [written] (by decide) arrowDeclared
      (.skip (by simp) .nil)
    intro operand member
    exact (List.mem_singleton.mp member).symm ▸ known
  exact transport _ (transport _ (.grounded (.int 2)))

end Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.Exact.ClosedNumeric
