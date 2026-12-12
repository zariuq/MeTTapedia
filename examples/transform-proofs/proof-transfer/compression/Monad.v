Set Universe Polymorphism.
Record FunctorD (f:Type->Type) := mkFunctorD {
  mapD : forall A B:Type, (A->B)->f A->f B;
  mapConstD : forall A B:Type, A->f B->f A }.
Record PureD (f:Type->Type) := mkPureD {runPure : forall A:Type, A -> f A}.
Record BindD (f:Type->Type) := mkBindD {runBind : forall A B:Type, f A -> (A->f B) -> f B}.
Record SeqD (f:Type->Type) := mkSeqD {runSeq : forall A B:Type, f (A->B)->(unit->f A)->f B}.
Record SeqLD (f:Type->Type) := mkSeqLD {runSeqL : forall A B:Type, f A->(unit->f B)->f A}.
Record SeqRD (f:Type->Type) := mkSeqRD {runSeqR : forall A B:Type, f A->(unit->f B)->f B}.
Record ApplicativeD (f:Type->Type) := mkApplicativeD {
  projectFunctor : FunctorD f; projectPure : PureD f;
  projectSeq : SeqD f; projectSeqL : SeqLD f; projectSeqR : SeqRD f }.
Record MonadD (f:Type->Type) := mkMonadD {projectApp : ApplicativeD f; projectBind : BindD f}.
Definition constFn (A B:Type)(x:A)(y:B):A := x.
Definition composeFn (A B D:Type)(g:B->D)(f:A->B)(x:A) := g (f x).
Unset Universe Polymorphism.
