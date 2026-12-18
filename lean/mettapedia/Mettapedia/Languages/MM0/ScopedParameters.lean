module

public import Mettapedia.Languages.MM0.RelationalPresentation

/-!
# Scoped terms as the parameters of an MM0 proof

Positive relational schemata can pass whole terms to their premises or
conclusion. A public argument here is the term itself, including bindings.
The schemata do not inspect its constructors. The initial slots name the
free context. Local binders in different objects can share slots when
the sorts agree. Numbering the extended signature also permits a finite
ambient frame of schematic operators.

The ordinary MM0 reader recovers each object in its original context.
Literal proof checking and the presentation read back through native
binders give exactly the same consequences for these questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.ScopedParameters

open Mettapedia.OSLF.Binding (Signature Ctx Var Term varIdx get_varIdx SigMor rename_id)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open Kernel GSLTPresentation GSLTCompleteness GSLTCompilation

variable {T : Theory} {S : Signature}

/-- The binding signature with no ambient schematic variables. -/
abbrev Ground (T : Theory) := signature (mm0Sig T) (emptyFrame (mm0Sig T)).arity

def scope (Γ : Ctx (mm0Sig T)) : Context := Γ.map fun s => .bound s.val

def environment (Γ : Ctx (mm0Sig T)) : VarEnv (mm0Sig T) Γ :=
  let vars := ctxVars (S := mm0Sig T) Γ
  fun i => vars[i]?

def slot {Γ : Ctx (mm0Sig T)} (s : MM0Sort T) (v : Var Γ s) : Nat :=
  (varIdx (S := mm0Sig T) v).val

theorem environment_slot {Γ : Ctx (mm0Sig T)} {s : MM0Sort T} (v : Var Γ s) :
    environment Γ (slot s v) = some ⟨s,v⟩ := by
  induction v with
  | zero => rfl
  | succ v ih =>
    simp only [environment, slot, varIdx, Fin.val_succ, ctxVars, List.getElem?_cons_succ,
      List.getElem?_map] at ih ⊢
    rw [ih]
    rfl

theorem scope_slot {Γ : Ctx (mm0Sig T)} {s : MM0Sort T} (v : Var Γ s) (extra : Context) :
    (scope Γ ++ extra)[slot s v]? = some (.bound s.val) := by
  have same := get_varIdx (S := mm0Sig T) v
  rw [List.getElem?_append_left (by simp [scope, slot])]
  simp [scope,slot,← List.get_eq_getElem,same]

def noParameters (T : Theory) : RegMap T (emptyFrame (mm0Sig T)) := fun _ => none

section Object

variable {Γ : Ctx (mm0Sig T)} {s : MM0Sort T}

/-- The extra prefix belongs to earlier objects. The new names all
start after that prefix, and only the free variables use the scope. -/
def write (start : Nat) (t : Term (Ground T) Γ s) : Preterm × List Nat :=
  encodeTerm (B := emptyFrame (mm0Sig T)) PEmpty.elim slot start t

theorem slot_environment {Γ : Ctx (mm0Sig T)} {s : MM0Sort T} {v : Var Γ s}
    {i : Nat} (h : environment Γ i = some ⟨s,v⟩) : slot s v = i := by
  induction Γ generalizing i s with
  | nil => cases v
  | cons q Γ ih =>
    cases i with
    | zero =>
      simp only [environment,ctxVars,List.getElem?_cons_zero,Option.some.injEq] at h
      cases h
      rfl
    | succ i =>
      simp only [environment,ctxVars,List.getElem?_cons_succ,List.getElem?_map] at h
      obtain ⟨⟨t,w⟩,get,e⟩ := Option.map_eq_some_iff.mp h
      cases e
      exact congrArg Nat.succ (ih get)

theorem environment_refl (Γ : Ctx (mm0Sig T)) :
    EnvRel (environment Γ) (environment Γ) [] := by
  refine ⟨fun i j e => congrArg (environment Γ) (show i = j from e),?_⟩
  intro i j s r v w hv hw same
  obtain ⟨rfl,he⟩ := sameVar_eq (S := mm0Sig T) same
  obtain rfl := eq_of_heq he
  exact (slot_environment hv).symm.trans (slot_environment hw)

/-- A partial reading cannot depend on the names of bound variables.
In particular, renaming cannot turn an escaped variable into a local. -/
theorem readAt_alpha {U : Theory} {c : Context} {x y : Preterm}
    (same : U.termSignature = T.termSignature) (eq : AlphaEq U c x y)
    (Γ : Ctx (mm0Sig T)) (s : MM0Sort T) :
    readTermAt (noParameters T) (environment Γ) s x =
      readTermAt (noParameters T) (environment Γ) s y := by
  have move {a b : Preterm} (pair : AlphaEq U c a b) {t : Term (Ground T) Γ s}
      (h : ReadsTerm (noParameters T) (environment Γ) b s t) :
      ReadsTerm (noParameters T) (environment Γ) a s t :=
    AlphaEqUnder.readsTerm_left (regMap := noParameters T) (fun _ _ _ h => nomatch h)
      (AlphaEqUnder.changeTheory pair same) (fun _ _ _ _ => rfl) (environment_refl Γ) h
  apply Option.ext
  intro t
  rw [readTermAt_eq_some_iff,readTermAt_eq_some_iff]
  exact ⟨move (alphaEqUnder_symm eq),move eq⟩

theorem write_spec (hn : binderSortsNonFree T = true) (extra : Context)
    (wf : Context.WellFormed T.sortSignature (scope Γ ++ extra)) (t : Term (Ground T) Γ s) :
    let a := write (scope Γ ++ extra).length t
    (∀ i ∈ a.2, DummyAllowedVal T i) ∧
    Preterm.HasType T.termSignature (scope Γ ++ extra ++ a.2.map Binder.bound) a.1 [] s.val ∧
    readTermAt (noParameters T) (environment Γ) s a.1 = some t := by
  have spec := encodeTerm_spec (B := emptyFrame (mm0Sig T)) (regMap := noParameters T)
    hn (fun i => nomatch i) PEmpty.elim t (scope Γ ++ extra) slot wf (fun i => nomatch i)
    (fun _ v => ⟨(List.getElem?_eq_some_iff.mp (scope_slot v extra)).1,scope_slot v extra⟩)
  refine ⟨spec.1,spec.2.1,(readTermAt_eq_some_iff ..).mpr ?_⟩
  have h := spec.2.2.2 (environment Γ) (fun _ v => v)
    (fun _ v => environment_slot v) (fun i => nomatch i)
  rw [rename_id (S := Ground T) t] at h
  exact h

/-- Several objects can use the same positions for local binders.
Only their ordered sorts need to agree at every position used. -/
structure Batch (n : Nat) where
  bound : List Nat
  terms : Fin n → Preterm

def Batch.prepend {n : Nat} (rest : Batch n) (p : Preterm) (ds : List Nat) : Batch (n+1) :=
  ⟨ds, Fin.cons (α := fun _ => Preterm) p rest.terms⟩

/-- Try to place each term at the start of the common local context.
An incompatible telescope gets fresh positions after the existing ones.
Variables in the ambient scope are never moved. -/
def writeAll : {n : Nat} → Nat → (Fin n → Term (Ground T) Γ s) → Batch n
  | 0, _, _ => ⟨[],Fin.elim0⟩
  | n+1, start, xs =>
    let rest := writeAll (n := n) start (fun i => xs i.succ)
    let a := write start (xs 0)
    if a.2 <+: rest.bound then rest.prepend a.1 rest.bound
    else if rest.bound <+: a.2 then rest.prepend a.1 a.2
    else
      let fresh := write (start + rest.bound.length) (xs 0)
      rest.prepend fresh.1 (rest.bound ++ fresh.2)

private theorem weaken_slots {ctx : Context} {ds es : List Nat} (h : ds <+: es)
    {p : Preterm} (ok : Preterm.HasType T.termSignature (ctx ++ ds.map Binder.bound) p [] s.val) :
    Preterm.HasType T.termSignature (ctx ++ es.map Binder.bound) p [] s.val := by
  obtain ⟨more,rfl⟩ := h
  simpa only [List.append_assoc,List.map_append] using ok.weakenContext (more.map Binder.bound)

theorem writeAll_spec (hn : binderSortsNonFree T = true) {n : Nat} (extra : Context)
    (wf : Context.WellFormed T.sortSignature (scope Γ ++ extra))
    (xs : Fin n → Term (Ground T) Γ s) :
    let batch := writeAll (scope Γ ++ extra).length xs
    (∀ i ∈ batch.bound, DummyAllowedVal T i) ∧
    ∀ j, Preterm.HasType T.termSignature (scope Γ ++ extra ++ batch.bound.map Binder.bound)
      (batch.terms j) [] s.val ∧
      readTermAt (noParameters T) (environment Γ) s (batch.terms j) = some (xs j) := by
  induction n with
  | zero => simp [writeAll]
  | succ n ih =>
    let start := (scope Γ ++ extra).length
    let tail := fun i : Fin n => xs i.succ
    let rest := writeAll start tail
    obtain ⟨allowed,points⟩ := ih tail
    have insert (p : Preterm) (ds : List Nat)
        (extendsOld : rest.bound <+: ds)
        (ok : Preterm.HasType T.termSignature (scope Γ ++ extra ++ ds.map Binder.bound) p [] s.val)
        (read : readTermAt (noParameters T) (environment Γ) s p = some (xs 0)) :
        ∀ j, Preterm.HasType T.termSignature (scope Γ ++ extra ++ ds.map Binder.bound)
          ((rest.prepend p ds).terms j) [] s.val ∧
          readTermAt (noParameters T) (environment Γ) s ((rest.prepend p ds).terms j) =
            some (xs j) := by
      intro j
      cases j using Fin.cases with
      | zero => exact ⟨ok,read⟩
      | succ k => exact ⟨weaken_slots extendsOld (points k).1,(points k).2⟩
    obtain ⟨new,typed,read⟩ := write_spec hn extra wf (xs 0)
    rw [writeAll]
    dsimp only
    split
    · rename_i fits
      exact ⟨allowed,insert _ _ List.prefix_rfl (weaken_slots fits typed) read⟩
    split
    · rename_i fits
      exact ⟨new,insert _ _ fits typed read⟩
    · have ext := context_wf_append_dummies wf allowed
      rw [List.append_assoc] at ext
      have advance : (scope Γ ++ (extra ++ rest.bound.map Binder.bound)).length =
          start + rest.bound.length := by
        simp only [start,List.length_append,List.length_map,Nat.add_assoc]
      have fresh := write_spec hn _ ext (xs 0)
      rw [advance] at fresh
      obtain ⟨added,ok,seen⟩ := fresh
      refine ⟨?_,insert _ _ (List.prefix_append _ _) ?_ seen⟩
      · intro i hi
        exact (List.mem_append.mp hi).elim (allowed i) (added i)
      · simpa only [Batch.prepend,List.append_assoc,List.map_append] using ok

/-- If the individual telescopes admit a common prefix allocation,
the output is the least such allocation. Each object keeps exactly the
same preterm as when written alone. -/
theorem least_shared {n : Nat} (start : Nat) (xs : Fin n → Term (Ground T) Γ s)
    (pool : List Nat) (fits : ∀ i, (write start (xs i)).2 <+: pool) :
    let result := writeAll start xs
    result.bound <+: pool ∧ ∀ i,
      (write start (xs i)).2 <+: result.bound ∧ result.terms i = (write start (xs i)).1 := by
  induction n with
  | zero => simp [writeAll]
  | succ n ih =>
    let tail := fun i : Fin n => xs i.succ
    let rest := writeAll start tail
    obtain ⟨within,points⟩ := ih tail (fun i => fits i.succ)
    rw [writeAll]
    dsimp only
    split
    · rename_i old
      refine ⟨within,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨old,rfl⟩
      | succ k => exact points k
    · rename_i new
      have extend := (List.prefix_or_prefix_of_prefix (fits 0) within).resolve_left new
      rw [ite_eq_left extend]
      refine ⟨fits 0,?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨List.prefix_rfl,rfl⟩
      | succ k => exact ⟨(points k).1.trans extend,(points k).2⟩

end Object

section Numbered

variable (N : Numbering S) (provable : S.Srt → Bool)
  (rules : List (Nat × TheoremDecl))

/-- The constructor map into the signature used by the MM0 term reader. -/
def constructors : SigMor S (Ground (N.table provable rules)) where
  sortMap := N.sortMap provable rules
  opMap o := .inl (N.opMap provable rules o)
  carriesArity _ := rfl

theorem scope_wf (Γ : Ctx S) :
    Context.WellFormed (N.table provable rules).sortSignature
      (scope (Γ.map (N.sortMap provable rules))) := by
  suffices ∀ c, Context.Extension (N.table provable rules).sortSignature c
      (scope (Γ.map (N.sortMap provable rules))) from this []
  intro c
  induction Γ generalizing c with
  | nil => exact .nil _
  | cons s Γ ih => exact .cons (.bound (N.sort_found provable rules s) rfl) (ih _)

variable [DecidableEq S.Srt]

def operatorReader : (constructors N provable rules).OperatorReader where
  read := fun o => match o with
    | .inl op => (N.reader provable rules).read op
    | .inr _ => none
  projects := by
    intro s o a h
    cases o with
    | inl op => exact congrArg Sum.inl ((N.reader provable rules).projects op a h)
    | inr _ => cases h

/-- External syntax can be read using only the signature and the free
context. Temporary positions are supplied by constructor applications. -/
def read (Γ : Ctx S) (s : S.Srt) (e : Preterm) : Option (Term S Γ s) := do
  let F := constructors N provable rules
  let t ← readTermAt (noParameters (N.table provable rules))
    (environment (Γ.map F.sortMap)) (F.sortMap s) e
  SigMor.OperatorReader.readTerm F (operatorReader N provable rules) t

variable {Γ : Ctx S} {s : S.Srt} {n : Nat}

/-- A common ordered context suffices for the family of expressions.
Each expression keeps the ambient variables in their original positions. -/
def batch (xs : Fin n → Term S Γ s) : Batch n :=
  writeAll (scope (Γ.map (N.sortMap provable rules))).length (fun i => (constructors N provable rules).onTerm (xs i))

def context (xs : Fin n → Term S Γ s) : Context :=
  scope (Γ.map (N.sortMap provable rules)) ++ (batch N provable rules xs).bound.map Binder.bound

theorem batch_spec (xs : Fin n → Term S Γ s) :
    let T := N.table provable rules
    let ctx := context N provable rules xs
    Context.WellFormed T.sortSignature ctx ∧
    ∀ i, let e := (batch N provable rules xs).terms i
      Preterm.HasType T.termSignature ctx e [] (N.sort s).val ∧
      read N provable rules Γ s e = some (xs i) := by
  let F := constructors N provable rules
  have wf := scope_wf N provable rules Γ
  have all := writeAll_spec (N.nonFree provable rules) []
    (Γ := Γ.map F.sortMap) (by rwa [List.append_nil]) (fun i => F.onTerm (xs i))
  simp only [List.append_nil] at all
  obtain ⟨allowed,points⟩ := all
  refine ⟨context_wf_append_dummies wf allowed, fun i => ?_⟩
  obtain ⟨ht,hr⟩ := points i
  refine ⟨ht,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,hr,?_⟩
  exact SigMor.OperatorReader.readTerm_roundtrip F (operatorReader N provable rules)
    (fun o => N.read_op provable rules o) (xs i)

end Numbered

open RelationalPresentation

section Predicates

open Mettapedia.OSLF.Binding (mapArities)

variable {m : Nat} (a : Fin m → Nat) (N : Numbering S) (d : S.Srt)

/-- Extend the object signature by a sort of statements and a symbol
for each predicate. No object constructor takes an argument of that sort. -/
abbrev extended : Signature where
  Srt := Option S.Srt
  Op sort := match sort with
    | none => Fin m
    | some s => S.Op s
  arity := fun {sort} => match sort with
    | none => fun h => List.replicate (a h) ([], some d)
    | some _ => fun o => mapArities some (S.arity o)

def includeObjects : SigMor S (extended a d) where
  sortMap := some
  opMap o := o
  carriesArity _ := rfl

def projectObjects : (includeObjects a d).OperatorReader where
  read := fun o => some o
  projects := by intro _ _ _ e; cases e; rfl

def separate : (Σ s, (extended a d).Op s) ≃ ((Σ s, S.Op s) ⊕ Fin m) where
  toFun
    | ⟨some s,o⟩ => .inl ⟨s,o⟩
    | ⟨none,h⟩ => .inr h
  invFun
    | .inl ⟨s,o⟩ => ⟨some s,o⟩
    | .inr h => ⟨none,h⟩
  left_inv := by rintro ⟨_ | s,o⟩ <;> rfl
  right_inv := by rintro (⟨s,o⟩ | h) <;> rfl

def numbering : Numbering (extended a d) where
  sorts := N.sorts + 1
  symbols := N.symbols + m
  sort := (Equiv.optionCongr N.sort).trans (finSuccEquiv _).symm
  op := (separate a d).trans ((Equiv.sumCongr N.op (Equiv.refl _)).trans finSumFinEquiv)

variable [DecidableEq S.Srt]

def vocabulary : Vocabulary a :=
  Vocabulary.ofNumbering (numbering a N d) (some d) none (fun i => i)
    Function.injective_id (fun _ => rfl)

theorem nonfree {n : Nat} (rules : Fin n → Clause a) :
    binderSortsNonFree ((vocabulary a N d).compile rules) = true :=
  (numbering a N d).nonFree (fun t => decide (t = none)) []

variable {Γ : Ctx S} {k : Nat}

def lift (t : Term S Γ d) := (includeObjects a d).onTerm t

/-- Only the predicate sort is provable. -/
def claims (s : (extended a d).Srt) : Bool := decide (s = none)

def objects (xs : Fin k → Term S Γ d) : Batch k :=
  batch (numbering a N d) (claims a d) [] (fun i => lift a d (xs i))

def publicContext (xs : Fin k → Term S Γ d) : Context :=
  context (numbering a N d) (claims a d) [] (fun i => lift a d (xs i))

/-- The reader does not use a dictionary of the sequent's terms. -/
def recoverTerm (Γ : Ctx S) (e : Preterm) : Option (Term S Γ d) := do
  let t ← read (numbering a N d) (claims a d) [] (Γ.map some) (some d) e
  SigMor.OperatorReader.readTerm (includeObjects a d) (projectObjects a d) t

theorem objects_spec (xs : Fin k → Term S Γ d) :
    let V := vocabulary a N d
    let ctx := publicContext a N d xs
    Context.WellFormed V.syntaxTable.sortSignature ctx ∧
    ∀ i, let e := (objects a N d xs).terms i
      Preterm.HasType V.syntaxTable.termSignature ctx e [] V.objectSort ∧
      recoverTerm a N d Γ e = some (xs i) := by
  obtain ⟨wf,terms⟩ := batch_spec (numbering a N d) (claims a d) [] (fun i => lift a d (xs i))
  refine ⟨wf,fun i => ⟨(terms i).1,?_⟩⟩
  refine Option.bind_eq_some_iff.mpr ⟨_,(terms i).2,?_⟩
  exact SigMor.OperatorReader.readTerm_roundtrip (includeObjects a d) (projectObjects a d)
    (fun _ => rfl) (xs i)

end Predicates

section Consequence

variable {m n : Nat} (a : Fin m → Nat) (N : Numbering S) (d : S.Srt)
  [DecidableEq S.Srt] {Γ : Ctx S}

def predicate? (m start id : Nat) : Option (Fin m) :=
  if h : start ≤ id ∧ id - start < m then some ⟨id-start,h.2⟩ else none

theorem predicate?_symbol (h : Fin m) :
    predicate? m N.symbols ((vocabulary a N d).symbol h) = some h := by
  change predicate? m N.symbols (N.symbols + h.val) = some h
  simp [predicate?]

/-- Recover the predicate and all its arguments from a single public
MM0 statement. The decoder takes no list of source objects. -/
def readAtom (Γ : Ctx S) (e : Preterm) : Option (Atom a (Term S Γ d)) := do
  let (.term id, args) := spine e | none
  let h ← predicate? m N.symbols id
  let xs ← args.mapM (recoverTerm a N d Γ)
  if eq : xs.length = a h then
    some ⟨h,fun i => xs.get (i.cast eq.symm)⟩
  else none

theorem readAtom_of_args (x : Atom a (Term S Γ d)) (args : Fin (a x.head) → Preterm)
    (read : ∀ i, recoverTerm a N d Γ (args i) = some (x.args i)) :
    readAtom a N d Γ ((vocabulary a N d).atom ⟨x.head,args⟩) = some x := by
  have mapped : (List.ofFn args).mapM (recoverTerm a N d Γ) = some (List.ofFn x.args) := by
    refine List.mapM_eq_some_iff_forall₂.mpr ?_
    apply List.forall₂_of_length_eq_of_get
    · simp
    · intro i hi _
      simpa only [List.get_eq_getElem, List.getElem_ofFn] using read ⟨i,by simpa using hi⟩
  simp only [readAtom, Vocabulary.atom, spine_applyArgs_term, predicate?_symbol,
    mapped, Option.bind_eq_bind, Option.bind]
  rw [dite_eq_left (List.length_ofFn)]
  exact congrArg (fun f => some (Atom.mk x.head f)) (funext fun i => by simp)

variable [DecidableEq (Term S Γ d)] (ps : List (Atom a (Term S Γ d))) (witness : Term S Γ d)

/-- Every distinct argument in the question is emitted once. A rule
may need a witness even for a question with no arguments. -/
def values : (vocabulary a N d).Parameters
    (publicContext a N d (recover ps witness)) (Fin (width ps + 1)) where
  write := (objects a N d (recover ps witness)).terms
  read e := number ps ((recoverTerm a N d Γ e).getD witness)
  left i := by
    dsimp only
    rw [((objects_spec a N d (recover ps witness)).2 i).2]
    exact number_recover ps witness i
  typed i := ((objects_spec a N d (recover ps witness)).2 i).1

theorem values_stable (rules : Fin n → Clause a) :
    (values a N d ps witness).RespectsAlpha rules := by
  intro c x y pair
  have h : recoverTerm a N d Γ x = recoverTerm a N d Γ y := by
    unfold recoverTerm read
    dsimp only
    let f := constructors (numbering a N d) (claims a d) []
    erw [readAt_alpha (U := (vocabulary a N d).compile rules)
      (T := (numbering a N d).table (claims a d) []) rfl pair
      ((Γ.map some).map f.sortMap) (f.sortMap (some d))]
  change number ps ((recoverTerm a N d Γ x).getD witness) =
    number ps ((recoverTerm a N d Γ y).getD witness)
  rw [h]

omit [DecidableEq S.Srt] [DecidableEq (Term S Γ d)] in
theorem public_ground (xs : Fin n → Term S Γ d) : GroundRegular (publicContext a N d xs) := by
  intro b mem s deps hb
  rcases List.mem_append.mp mem with l | r
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp l
    cases hb
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp r
    cases hb

def encode (x : Atom a (Term S Γ d)) : Preterm :=
  (vocabulary a N d).encode (values a N d ps witness) (x.map (number ps))

theorem read_encode {x : Atom a (Term S Γ d)} (h : x ∈ ps) :
    readAtom a N d Γ (encode a N d ps witness x) = some x := by
  apply readAtom_of_args
  intro i
  exact (((objects_spec a N d (recover ps witness)).2 (number ps (x.args i))).2).trans
    (congrArg some (recover_number ps witness x h i))

theorem read_sequent :
    (ps.map (encode a N d ps witness)).mapM (readAtom a N d Γ) = some ps := by
  apply List.mapM_eq_some_iff_forall₂.mpr
  apply List.forall₂_of_length_eq_of_get
  · simp
  · intro i hi hj
    simp only [List.get_eq_getElem,List.getElem_map]
    exact read_encode a N d ps witness (List.getElem_mem hj)

theorem checkable_iff (rules : Fin n → Clause a)
    (xs : List (Atom a (Term S Γ d))) (x : Atom a (Term S Γ d)) :
    let V := vocabulary a N d
    let ps := xs ++ [x]
    (V.encoding rules (values a N d ps witness)).Checkable
      (xs.map (Atom.map (number ps))) (x.map (number ps)) ↔
      (theory rules (Term S Γ d)).Derives (· ∈ xs) x :=
  ((vocabulary a N d).checkable_iff rules (values a N d (xs ++ [x]) witness)
    (objects_spec a N d (recover (xs ++ [x]) witness)).1 _ _).trans
      (support_iff rules xs x witness)

/-- The order of hypotheses, including repeated hypotheses, is part
of the independently generated MM0 statement. -/
def statement (xs : List (Atom a (Term S Γ d))) (x : Atom a (Term S Γ d)) : TheoremDecl :=
  let seq := xs ++ [x]
  let enc := encode a N d seq witness
  TheoremDecl.mk (publicContext a N d (recover seq witness)) (xs.map enc) (enc x)

theorem statement_checked (xs : List (Atom a (Term S Γ d))) (x : Atom a (Term S Γ d)) :
    let V := vocabulary a N d
    TheoremDecl.check V.syntaxTable.sortSignature V.syntaxTable.termSignature
      (statement a N d witness xs x) = true := by
  let seq := xs ++ [x]
  let V := vocabulary a N d
  let P := values a N d seq witness
  have typed (b : Atom a (Term S Γ d)) :=
    V.statement ((b.map (number seq)).map P.write) (fun i => P.typed _)
  apply (TheoremDecl.check_iff ..).mpr
  refine ⟨(objects_spec a N d (recover seq witness)).1,?_,typed x⟩
  intro p hp
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
  exact typed b

theorem statement_read (xs : List (Atom a (Term S Γ d))) (x : Atom a (Term S Γ d)) :
    let decl := statement a N d witness xs x
    (decl.hypotheses ++ [decl.conclusion]).mapM (readAtom a N d Γ) = some (xs ++ [x]) := by
  have h := read_sequent a N d (xs ++ [x]) witness
  rw [List.map_append,List.map_singleton] at h
  exact h

end Consequence

section GSLT

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps (DerivFrom)
open GSLTPresentability
open Mettapedia.OSLF.Binding.ContextualFamily (Judgment)

variable {m n : Nat} {a : Fin m → Nat} {s : S.Srt} {Γ : Ctx S} {F : Frame S}
  [DecidableEq S.Srt] [DecidableEq (Object S s Γ F)]
  (N : Numbering (signature S F.arity)) (rules : Fin n → Clause a)
  (witness : Object S s Γ F)
  (xs : List (Atom a (Object S s Γ F))) (x : Atom a (Object S s Γ F))

/-- The rule table depends only on the signature and the relational
schemata. Non-public intermediate witnesses can be reindexed, since a
schema cannot branch on the internal syntax of an argument. -/
theorem derivable_iff :
    let V := vocabulary a N s
    let T := V.compile rules
    let claim := statement a N s witness xs x
    (instances (presentation rules s Γ) F).Derives
      (· ∈ xs.map (judgment s Γ)) (judgment s Γ x) ↔
      ∃ (ds : List Nat) (pf : ProofWitness),
        (∀ i ∈ ds, DummyAllowedVal T i) ∧
        pf.check T.termSignature T.definitionSignature T.theoremSignature
          (claim.arguments ++ ds.map Binder.bound) claim.hypotheses claim.conclusion = true := by
  have h := (open_instances_iff rules s Γ xs x).trans
    (checkable_iff a N s witness rules xs x).symm
  simp only [GSLTPresentability.Encoding.Checkable, List.map_map] at h
  exact h

/-- Taking the alpha quotient of whole inference instances can add
consequences in general. These generated questions have exactly the
same consequences even after that quotient. -/
theorem modulo_iff :
    let T := (vocabulary a N s).compile rules
    let d := statement a N s witness xs x
    GSLTQuotient.Modulo T d.arguments d.hypotheses d.conclusion ↔
      (instances (presentation rules s Γ) F).Derives
        (· ∈ xs.map (judgment s Γ)) (judgment s Γ x) := by
  let ps := xs ++ [x]
  have h := (vocabulary a N s).modulo_iff_derives rules (values a N s ps witness)
    (values_stable a N s ps witness rules) (xs.map (Atom.map (number ps))) (x.map (number ps))
  rw [List.map_map] at h
  exact h.trans ((support_iff rules xs x witness).trans
    (open_instances_iff rules s Γ xs x).symm)

/-- Read the generated MM0 theory back into the existing contextual
presentation. The two sides agree on open consequence. -/
theorem roundtrip :
    let T := (vocabulary a N s).compile rules
    let d := statement a N s witness xs x
    ∃ (Δ : Ctx (mm0Sig T)) (env : VarEnv (mm0Sig T) Δ)
      (B : Frame (mm0Sig T)) (reg : RegMap T B)
      (js : List (Judgment (mm0JudgeArity T) B))
      (hd : MM0Head T) (t : Term (signature (mm0Sig T) B.arity) Δ hd.val),
      ctxBoundData T d.arguments = some ⟨Δ,env⟩ ∧ ctxRegularFrame T d.arguments = some ⟨B,reg⟩ ∧
      List.Forall₂ (fun h j => ∃ u, j = ⟨j.head, Δ, .cons u .nil⟩ ∧
        ReadsTerm reg env h j.head.val u) d.hypotheses js ∧
      ReadsTerm reg env d.conclusion hd.val t ∧
      ((withHypotheses (mm0Presentation T) B js).Holds
        (B := emptyFrame (signature (mm0Sig T) B.arity))
        (freezeJudgment ⟨hd,Δ,.cons t .nil⟩) ↔
        (instances (presentation rules s Γ) F).Derives
          (· ∈ xs.map (judgment s Γ)) (judgment s Γ x)) := by
  obtain ⟨Δ,env,B,reg,js,hd,t,hb,hr,read,reads,jump⟩ := GSLTQuotient.read_declaration
    ((vocabulary a N s).table_checked rules) (nonfree a N s rules)
    (statement_checked a N s witness xs x) (public_ground a N s (recover (xs ++ [x]) witness))
  exact ⟨Δ,env,B,reg,js,hd,t,hb,hr,read,reads,jump.trans (modulo_iff N rules witness xs x)⟩

/-- A proof-producing translation without proof search. -/
def translate (proof : DerivFrom (presentation rules s Γ) F (Citation xs) (judgment s Γ x)) :
    ProofWitness :=
  emit rules (vocabulary a N s) (values a N s (xs ++ [x]) witness) (number (xs ++ [x])) xs proof

theorem translate_accepted
    (proof : DerivFrom (presentation rules s Γ) F (Citation xs) (judgment s Γ x)) :
    let T := (vocabulary a N s).compile rules
    let claim := statement a N s witness xs x
    (translate N rules witness xs x proof).check T.termSignature T.definitionSignature
      T.theoremSignature claim.arguments claim.hypotheses claim.conclusion = true :=
  emit_accepted rules (vocabulary a N s) (values a N s (xs ++ [x]) witness)
    (number (xs ++ [x])) xs x proof

/-- Recognition may change the site numbering. The consequence relation
is still the one of the supplied GSLT, including its ambient frame. -/
theorem recognized_iff [∀ t, DecidableEq (S.Op t)]
    (G : Mettapedia.GSLT.Compilation.Correctness.Presentation (arity S s a))
    (sites : Fin n ≃ G.Site) (sizes : Fin n → Nat)
    (frames : ∀ i, (G.rule (sites i)).frame = parameters s Γ (sizes i))
    (ok : readRules? s Γ G sites sizes frames = some rules) :
    let T := (vocabulary a N s).compile rules
    let claim := statement a N s witness xs x
    (instances G F).Derives (· ∈ xs.map (judgment s Γ)) (judgment s Γ x) ↔
      ∃ (ds : List Nat) (pf : ProofWitness),
        (∀ i ∈ ds, DummyAllowedVal T i) ∧
        pf.check T.termSignature T.definitionSignature T.theoremSignature
          (claim.arguments ++ ds.map Binder.bound) claim.hypotheses claim.conclusion = true := by
  have eq := recognized_instances rules s Γ G sites sizes frames ok F
  have rel := (Mettapedia.GSLT.InferenceTheory.mk.inj eq).2 |> eq_of_heq
  have rewrite := congrArg (fun r =>
    (Mettapedia.GSLT.InferenceTheory.mk (Mettapedia.OSLF.Binding.ContextualFamily.Judgment
      (arity S s a) F) r).Derives (· ∈ xs.map (judgment s Γ (F := F))) (judgment s Γ x)) rel
  exact (iff_of_eq rewrite).trans (derivable_iff N rules witness xs x)

/-- For an ordinary call with no premises supplied by the user, the
generated MM0 claim answers the same question as the least model of the
compiled Transform calls. The labelling must cover the judgments. -/
theorem transform_iff [∀ t, DecidableEq (S.Op t)]
    (G : Mettapedia.GSLT.Compilation.Correctness.Presentation (arity S s a))
    (sites : Fin n ≃ G.Site) (sizes : Fin n → Nat)
    (frames : ∀ i, (G.rule (sites i)).frame = parameters s Γ (sizes i))
    (ok : readRules? s Γ G sites sizes frames = some rules)
    {Q Y : Type} [DecidableEq Y] (label : Q → Y → Judgment (arity S s a) F)
    (covers : ∀ j, ∃ q v, label q v = j)
    (q : Q) (v : Y) (target : label q v = judgment s Γ x) :
    let T := (vocabulary a N s).compile rules
    let claim := statement a N s witness [] x
    (G.firings label).calls.leastModel q v ↔
      ∃ (ds : List Nat) (pf : ProofWitness),
        (∀ i ∈ ds, DummyAllowedVal T i) ∧
        pf.check T.termSignature T.definitionSignature T.theoremSignature
          (claim.arguments ++ ds.map Binder.bound) [] claim.conclusion = true := by
  rw [G.transform_iff_holds label covers,target,← instances_iff G F]
  have h := recognized_iff N rules witness [] x G sites sizes frames ok
  simp only [List.map_nil,List.not_mem_nil] at h
  exact h

end GSLT

end Mettapedia.Languages.MM0.ScopedParameters
