module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.KernelAnswers
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SetsOfSequents
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.WaysBack

/-!
# What a derivation can mention

A derivation makes up no names. A name in its conclusion stands in one of the lines or hypotheses that it uses, if the
inferences take all their terms from their premises. Some inferences do not, for example `after(zero, G, G)`, which
holds for all lists `G`. Then the name comes from another field of the conclusion. So a text says of each judgment what
is claimed.

* `avoids bad t`: no head of the tree `t` is in the set `bad`.
* `among operations names`: the heads that are to be avoided. They are some operations and any set of names.
* `Claimed`: what is claimed about the judgments with a number. There is no claim, or there are no such judgments, or
  the fields at the places `found` avoid the heads if those at `places` do.
* `Respected`: the sequents whose conclusion satisfies its claim if all hypotheses satisfy theirs.
* `InferenceCode.keepsClaims`: a test on an inference in numbers. It goes through the premises and collects the unknowns
  whose values avoid the heads. An inference that passes keeps the claims, for every set of names
  (`keeps_of_keepsClaims`).
* `respected_of_derived`: so what a text derives satisfies the claims, if the lines do. Here the text is imported into
  a longer one, and the numbers are those of the longer one.

This shows that something is not derived. A conclusion that mentions a name has no derivation from lines that do not.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns

variable {P K N : Type}

/-! ## Heads that do not occur -/

mutual
/-- **Whether no head of a tree is in `bad`.** -/
def avoids (bad : K → Bool) : Term K → Bool
  | .idx _ => true
  | .node k fields => !bad k && avoidsFields bad fields
termination_by structural t => t

/-- The same for all trees in a list of fields. -/
def avoidsFields (bad : K → Bool) : Fields K → Bool
  | .nil => true
  | .cons _ t rest => avoids bad t && avoidsFields bad rest
termination_by structural fields => fields
end

section Trees
variable {bad : K → Bool}

theorem avoids_node {k : K} {fields : Fields K} :
    avoids bad (.node k fields) = true ↔ bad k = false ∧ avoidsFields bad fields = true := by
  rw [avoids, Bool.and_eq_true, Bool.not_eq_true']

theorem avoidsFields_cons {n : Nat} {t : Term K} {rest : Fields K} :
    avoidsFields bad (.cons n t rest) = true ↔ avoids bad t = true ∧ avoidsFields bad rest = true := by
  rw [avoidsFields, Bool.and_eq_true]

theorem avoids_children : ∀ {fields : Fields K}, avoidsFields bad fields = true →
    ∀ t ∈ children fields, avoids bad t = true
  | .nil, _, _, mem => (List.not_mem_nil mem).elim
  | .cons _ _ _, passes, t, mem => by
      obtain ⟨first, others⟩ := avoidsFields_cons.mp passes
      rcases List.mem_cons.mp mem with rfl | mem
      · exact first
      · exact avoids_children others t mem

mutual
theorem avoids_lift (amount : Nat) (t : Term K) (cutoff : Nat) :
    avoids bad (Term.lift cutoff amount t) = avoids bad t := by
  match t with
  | .idx i => simp only [Term.lift]; split <;> rfl
  | .node k fields => rw [Term.lift, avoids, avoids, avoidsFields_lift amount fields cutoff]

theorem avoidsFields_lift (amount : Nat) (fields : Fields K) (cutoff : Nat) :
    avoidsFields bad (Term.Fields.lift cutoff amount fields) = avoidsFields bad fields := by
  match fields with
  | .nil => rfl
  | .cons n t rest =>
      rw [Term.Fields.lift, avoidsFields, avoidsFields, avoids_lift amount t (cutoff + n),
        avoidsFields_lift amount rest cutoff]
end

theorem avoids_underBinders {σ : Nat → Term K} (all : ∀ i, avoids bad (σ i) = true) (depth i : Nat) :
    avoids bad (underBinders depth σ i) = true := by
  by_cases below : i < depth
  · rw [underBinders_below _ below, avoids]
  · rw [underBinders_above _ (by omega), avoids_lift, all]

mutual
/-- Trees that avoid the heads can stand for the variables. -/
theorem avoids_substitute {σ : Nat → Term K} (all : ∀ i, avoids bad (σ i) = true) (t : Term K) :
    avoids bad (Term.substituteMany σ t) = avoids bad t := by
  match t with
  | .idx i => rw [Term.substituteMany_idx, all, avoids]
  | .node k fields => rw [substitute_node, avoids, avoids, avoidsFields_substitute all fields]

theorem avoidsFields_substitute {σ : Nat → Term K} (all : ∀ i, avoids bad (σ i) = true) (fields : Fields K) :
    avoidsFields bad (substituteFields σ fields) = avoidsFields bad fields := by
  match fields with
  | .nil => rfl
  | .cons n t rest =>
      rw [substitute_fields_cons, avoidsFields, avoidsFields, avoids_substitute (avoids_underBinders all n) t,
        avoidsFields_substitute all rest]
end

mutual
/-- The heads of a tree stay when other trees stand for its variables. -/
theorem avoids_of_substitute (σ : Nat → Term K) (t : Term K) :
    avoids bad (Term.substituteMany σ t) = true → avoids bad t = true := by
  match t with
  | .idx i => exact fun _ => rfl
  | .node k fields =>
      intro passes
      rw [substitute_node] at passes
      obtain ⟨here, inside⟩ := avoids_node.mp passes
      exact avoids_node.mpr ⟨here, avoidsFields_of_substitute σ fields inside⟩

theorem avoidsFields_of_substitute (σ : Nat → Term K) (fields : Fields K) :
    avoidsFields bad (substituteFields σ fields) = true → avoidsFields bad fields = true := by
  match fields with
  | .nil => exact fun _ => rfl
  | .cons n t rest =>
      intro passes
      rw [substitute_fields_cons] at passes
      obtain ⟨first, others⟩ := avoidsFields_cons.mp passes
      exact avoidsFields_cons.mpr ⟨avoids_of_substitute _ t first, avoidsFields_of_substitute σ rest others⟩
end
end Trees

/-! ## Instances of schemes -/

mutual
/-- The unknowns of a scheme that do not stand in an argument of another one. -/
def outside : Term (P ⊕ N) → List N
  | .idx _ => []
  | .node (.inl _) fields => outsideFields fields
  | .node (.inr n) _ => [n]
termination_by structural t => t

def outsideFields : Fields (P ⊕ N) → List N
  | .nil => []
  | .cons _ t rest => outside t ++ outsideFields rest
termination_by structural fields => fields
end

mutual
/-- Whether a scheme has an operation in `bad` that does not stand in an argument of an unknown. -/
def shows (bad : P → Bool) : Term (P ⊕ N) → Bool
  | .idx _ => false
  | .node (.inl p) fields => bad p || showsFields bad fields
  | .node (.inr _) _ => false
termination_by structural t => t

def showsFields (bad : P → Bool) : Fields (P ⊕ N) → Bool
  | .nil => false
  | .cons _ t rest => shows bad t || showsFields bad rest
termination_by structural fields => fields
end

section Instances
variable {bad : K → Bool} {operation : P → K} {value : N → Term K}

section Forth
variable {refused : P ⊕ N → Bool}

mutual
/-- **An instance avoids the heads if the scheme has none that is refused.** -/
theorem avoids_fill (operations : ∀ p, refused (.inl p) = false → bad (operation p) = false)
    (values : ∀ n, refused (.inr n) = false → avoids bad (value n) = true) (depth : Nat) (scheme : Term (P ⊕ N)) :
    avoids refused scheme = true → avoids bad (fill operation value depth scheme) = true := by
  match scheme with
  | .idx i => exact fun _ => by rw [fill, avoids]
  | .node (.inl p) fields =>
      intro passes
      obtain ⟨here, inside⟩ := avoids_node.mp passes
      rw [fill]
      exact avoids_node.mpr ⟨operations p here, avoids_fillFields operations values depth fields inside⟩
  | .node (.inr n) fields =>
      intro passes
      obtain ⟨here, inside⟩ := avoids_node.mp passes
      rw [fill, avoids_substitute, values n here]
      intro i
      unfold supplied
      cases found : (children (fillFields operation value depth fields))[i]? with
      | none => rfl
      | some t =>
          exact avoids_children (avoids_fillFields operations values depth fields inside) t
            (List.mem_of_getElem? found)

theorem avoids_fillFields (operations : ∀ p, refused (.inl p) = false → bad (operation p) = false)
    (values : ∀ n, refused (.inr n) = false → avoids bad (value n) = true) (depth : Nat) (fields : Fields (P ⊕ N)) :
    avoidsFields refused fields = true → avoidsFields bad (fillFields operation value depth fields) = true := by
  match fields with
  | .nil => exact fun _ => by rw [fillFields, avoidsFields]
  | .cons n t rest =>
      intro passes
      obtain ⟨first, others⟩ := avoidsFields_cons.mp passes
      rw [fillFields]
      exact avoidsFields_cons.mpr ⟨avoids_fill operations values (depth + n) t first,
        avoids_fillFields operations values depth rest others⟩
end
end Forth

mutual
/-- **If an instance avoids the heads, then so do the values of the unknowns outside.** -/
theorem avoids_of_fill (depth : Nat) (scheme : Term (P ⊕ N)) :
    avoids bad (fill operation value depth scheme) = true → ∀ n ∈ outside scheme, avoids bad (value n) = true := by
  match scheme with
  | .idx i => exact fun _ _ mem => (List.not_mem_nil mem).elim
  | .node (.inl p) fields =>
      intro passes
      rw [fill] at passes
      exact avoids_of_fillFields depth fields (avoids_node.mp passes).2
  | .node (.inr m) fields =>
      intro passes n mem
      rw [fill] at passes
      obtain rfl := List.mem_singleton.mp mem
      exact avoids_of_substitute _ _ passes

theorem avoids_of_fillFields (depth : Nat) (fields : Fields (P ⊕ N)) :
    avoidsFields bad (fillFields operation value depth fields) = true →
      ∀ n ∈ outsideFields fields, avoids bad (value n) = true := by
  match fields with
  | .nil => exact fun _ _ mem => (List.not_mem_nil mem).elim
  | .cons n t rest =>
      intro passes m mem
      rw [fillFields] at passes
      obtain ⟨first, others⟩ := avoidsFields_cons.mp passes
      rcases List.mem_append.mp mem with mem | mem
      · exact avoids_of_fill (depth + n) t first m mem
      · exact avoids_of_fillFields depth rest others m mem
end

section Back
variable {certain : P → Bool}

mutual
/-- And then no operation outside is one of the heads. -/
theorem shows_of_fill (operations : ∀ p, certain p = true → bad (operation p) = true) (depth : Nat)
    (scheme : Term (P ⊕ N)) :
    avoids bad (fill operation value depth scheme) = true → shows certain scheme = false := by
  match scheme with
  | .idx i => exact fun _ => rfl
  | .node (.inr m) fields => exact fun _ => rfl
  | .node (.inl p) fields =>
      intro passes
      rw [fill] at passes
      obtain ⟨here, inside⟩ := avoids_node.mp passes
      rw [shows, showsFields_of_fill operations depth fields inside, Bool.or_false]
      exact Bool.eq_false_iff.mpr fun yes => Bool.false_ne_true (here.symm.trans (operations p yes))

theorem showsFields_of_fill (operations : ∀ p, certain p = true → bad (operation p) = true) (depth : Nat)
    (fields : Fields (P ⊕ N)) :
    avoidsFields bad (fillFields operation value depth fields) = true → showsFields certain fields = false := by
  match fields with
  | .nil => exact fun _ => rfl
  | .cons n t rest =>
      intro passes
      rw [fillFields] at passes
      obtain ⟨first, others⟩ := avoidsFields_cons.mp passes
      rw [showsFields, shows_of_fill operations (depth + n) t first, showsFields_of_fill operations depth rest others,
        Bool.or_false]
end
end Back
end Instances

/-! ## Some of the fields -/

/-- Whether the fields at some places avoid the heads. -/
def avoidsAt (bad : K → Bool) (places : List Nat) (fields : Fields K) : Bool :=
  places.all fun n => (children fields)[n]?.all (avoids bad)

/-- The unknowns outside in the fields at some places. -/
def outsideAt (places : List Nat) (fields : Fields (P ⊕ N)) : List N :=
  places.flatMap fun n =>
    match (children fields)[n]? with
    | some t => outside t
    | none => []

/-- Whether an operation in `bad` stands outside in a field at one of some places. -/
def showsAt (bad : P → Bool) (places : List Nat) (fields : Fields (P ⊕ N)) : Bool :=
  places.any fun n => (children fields)[n]?.any (shows bad)

theorem child_lift {bad : K → Bool} (amount : Nat) : ∀ (fields : Fields K) (cutoff n : Nat),
    (children (Term.Fields.lift cutoff amount fields))[n]?.all (avoids bad) =
      (children fields)[n]?.all (avoids bad)
  | .nil, _, _ => rfl
  | .cons b t _, cutoff, 0 => avoids_lift amount t (cutoff + b)
  | .cons _ _ rest, cutoff, n + 1 => child_lift amount rest cutoff n

theorem avoidsAt_lift {bad : K → Bool} (cutoff amount : Nat) (places : List Nat) (fields : Fields K) :
    avoidsAt bad places (Term.Fields.lift cutoff amount fields) = avoidsAt bad places fields :=
  congrArg places.all (funext fun n => child_lift amount fields cutoff n)

section Places
variable {bad : K → Bool} {operation : P → K} {value : N → Term K}

theorem child_fill (depth : Nat) : ∀ (fields : Fields (P ⊕ N)) (n : Nat), ∃ d,
    (children (fillFields operation value depth fields))[n]? = (children fields)[n]?.map (fill operation value d)
  | .nil, _ => ⟨0, rfl⟩
  | .cons b _ _, 0 => ⟨depth + b, rfl⟩
  | .cons _ _ rest, n + 1 => child_fill depth rest n

theorem avoidsAt_fill {refused : P ⊕ N → Bool} (operations : ∀ p, refused (.inl p) = false → bad (operation p) = false)
    (values : ∀ n, refused (.inr n) = false → avoids bad (value n) = true) (depth : Nat) {places : List Nat}
    {fields : Fields (P ⊕ N)} (passes : avoidsAt refused places fields = true) :
    avoidsAt bad places (fillFields operation value depth fields) = true := by
  refine List.all_eq_true.mpr fun n mem => ?_
  have there := List.all_eq_true.mp passes n mem
  obtain ⟨d, same⟩ := child_fill (operation := operation) (value := value) depth fields n
  rw [same]
  cases found : (children fields)[n]? with
  | none => rfl
  | some t =>
      rw [found] at there
      exact avoids_fill operations values d t there

theorem avoids_of_fillAt (depth : Nat) {places : List Nat} {fields : Fields (P ⊕ N)}
    (passes : avoidsAt bad places (fillFields operation value depth fields) = true) :
    ∀ m ∈ outsideAt places fields, avoids bad (value m) = true := by
  intro m mem
  obtain ⟨n, inside, there⟩ := List.mem_flatMap.mp mem
  have here := List.all_eq_true.mp passes n inside
  obtain ⟨d, same⟩ := child_fill (operation := operation) (value := value) depth fields n
  rw [same] at here
  cases found : (children fields)[n]? with
  | none =>
      rw [found] at there
      exact (List.not_mem_nil there).elim
  | some t =>
      rw [found] at there here
      exact avoids_of_fill d t here m there

theorem showsAt_of_fill {certain : P → Bool} (operations : ∀ p, certain p = true → bad (operation p) = true)
    (depth : Nat) {places : List Nat} {fields : Fields (P ⊕ N)}
    (passes : avoidsAt bad places (fillFields operation value depth fields) = true) :
    showsAt certain places fields = false := by
  refine List.any_eq_false.mpr fun n mem => ?_
  have here := List.all_eq_true.mp passes n mem
  obtain ⟨d, same⟩ := child_fill (operation := operation) (value := value) depth fields n
  rw [same] at here
  cases found : (children fields)[n]? with
  | none => exact Bool.false_ne_true
  | some t =>
      rw [found] at here
      exact Bool.eq_false_iff.mp (shows_of_fill operations d t here)
end Places

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term Fields mapFieldHeads)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open GuardedPremises (Facts Query)
open SortInstantiation (arities)
open JudgmentsWithProofs

/-! ## Claims -/

/-- **The heads that are to be avoided**: some operations, given by their numbers, and a set of names. -/
def among (operations : List Nat) (names : Nat → Bool) : HeadCode → Bool
  | .operation i _ => operations.contains i
  | .unknown n => names n
  | _ => false

section Among
variable {operations : List Nat} {names : Nat → Bool}

/-- What is not avoided for all names is not avoided at other sorts either. -/
theorem among_upper (sorts : List SortCode) :
    ∀ k, among operations (fun _ => true) k = false → among operations names (k.subst sorts) = false
  | .operation _ _, other => other
  | .unknown _, no => nomatch no
  | .splice _ _ _, _ | .lambda _ _, _ | .multiLambda _ _ _, _ | .substitute _ _, _ | .collection _ _ _, _
  | .judgment _ _, _ | .test _ _, _ => rfl

/-- An operation that is to be avoided stays one at other sorts. -/
theorem among_lower (sorts : List SortCode) :
    ∀ k, among operations (fun _ => false) k = true → among operations names (k.subst sorts) = true
  | .operation _ _, one => one
  | .unknown _, no | .splice _ _ _, no | .lambda _ _, no | .multiLambda _ _ _, no | .substitute _ _, no
  | .collection _ _ _, no | .judgment _ _, no | .test _ _, no => nomatch no
end Among

/-- **What is claimed about the judgments with a number.** -/
inductive Claimed
  /-- Nothing is claimed. -/
  | nothing
  /-- No such judgment is derived. -/
  | never
  /-- If the fields at `places` avoid the heads, then so do the fields at the places `found`. -/
  | implies (places found : List Nat)

/-- Whether a claim holds of the fields of a judgment. -/
def Claimed.holds (bad : HeadCode → Bool) (fields : Fields HeadCode) : Claimed → Bool
  | .nothing => true
  | .never => false
  | .implies given found => !avoidsAt bad given fields || avoidsAt bad found fields

theorem Claimed.holds_implies {bad : HeadCode → Bool} {fields : Fields HeadCode} {given found : List Nat} :
    (Claimed.implies given found).holds bad fields = true ↔
      (avoidsAt bad given fields = true → avoidsAt bad found fields = true) := by
  rw [Claimed.holds, Bool.or_eq_true, Bool.not_eq_true']
  cases avoidsAt bad given fields <;> simp

section Satisfied
variable (claimed : Nat → Claimed) (bad : HeadCode → Bool)

/-- **Whether a judgment satisfies the claim about its number.** -/
def satisfies : Tree → Bool
  | .node (.judgment i _) fields => (claimed i).holds bad fields
  | _ => true

/-- **The sequents whose conclusion satisfies its claim if all hypotheses satisfy theirs.** -/
def Respected (q : SequentCode) : Prop :=
  (∀ h ∈ q.hypotheses, satisfies claimed bad h = true) → satisfies claimed bad q.conclusion = true

variable {claimed bad}

theorem satisfies_lift (amount : Nat) : ∀ t : Tree, satisfies claimed bad (t.lift 0 amount) = satisfies claimed bad t
  | .idx i => by rw [Term.lift]; split <;> rfl
  | .node k fields => by
      rw [Term.lift]
      cases k with
      | judgment i ss =>
          change (claimed i).holds bad (Term.Fields.lift 0 amount fields) = (claimed i).holds bad fields
          cases claimed i with
          | nothing => rfl
          | never => rfl
          | implies given found => rw [Claimed.holds, Claimed.holds, avoidsAt_lift, avoidsAt_lift]
      | _ => rfl
end Satisfied

/-! ## A test -/

namespace Claimed
section Test
variable (claimed : Nat → Claimed) (operations : List Nat)

/-- What the test refuses in a scheme: all names, the operations that are to be avoided, and the unknowns that are not
in the list `known`. -/
def refused (known : List Nat) : HeadCode ⊕ Nat → Bool :=
  Sum.elim (among operations fun _ => true) fun n => !known.contains n

/-- Whether a hypothesis of a premise satisfies its claim, if the values of the unknowns `known` avoid the heads. -/
def assumable (known : List Nat) : SchemeTree → Bool
  | .node (.inl (.judgment i _)) fields =>
      match claimed i with
      | .nothing => true
      | .never => false
      | .implies _ found => avoidsAt (refused operations known) found fields
  | _ => false

/-- **What a premise adds to the unknowns whose values avoid the heads.** No answer means that the premise does not
hold. -/
def learn (known : List Nat) (a : PremiseCode) : Option (List Nat) :=
  bif a.hypotheses.all (assumable claimed operations known) then
    match a.judgment with
    | .node (.inl (.judgment i _)) fields =>
        match claimed i with
        | .nothing => some known
        | .never => none
        | .implies given found =>
            bif avoidsAt (refused operations known) given fields then
              bif showsAt (among operations fun _ => false) found fields then none
              else some (outsideAt found fields ++ known)
            else some known
    | _ => some known
  else some known

/-- The same for a list of premises, one after the other. -/
def learnFrom : List PremiseCode → List Nat → Option (List Nat)
  | [], known => some known
  | a :: premises, known => (learn claimed operations known a).bind (learnFrom premises)

/-- **A test on an inference in numbers.** It starts with the unknowns in the given fields of the conclusion and goes
through the premises, as many times as there are premises. Then the unknowns in the other fields have to be known, and
no name and none of the `operations` may stand there. If a premise shows one of the `operations` where the claims
exclude it, then the premise does not hold, and there is nothing to test. -/
def _root_.Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.InferenceCode.keepsClaims (c : InferenceCode) :
    Bool :=
  match c.conclusion with
  | .node (.inl (.judgment i _)) fields =>
      match claimed i with
      | .nothing => true
      | .never =>
          (learnFrom claimed operations (List.replicate c.premises.length c.premises).flatten []).isNone
      | .implies given found =>
          match learnFrom claimed operations (List.replicate c.premises.length c.premises).flatten
            (outsideAt given fields) with
          | none => true
          | some known => avoidsAt (refused operations known) found fields
  | _ => false
end Test

/-! ## The test is right -/

section Right
variable {claimed : Nat → Claimed} {operations : List Nat} {names : Nat → Bool} {sorts : List SortCode}
  {values : List Tree}

variable (operations names values) in
/-- The values of the unknowns in a list avoid the heads. -/
def Known (known : List Nat) : Prop :=
  ∀ n ∈ known, avoids (among operations names) (values[n]?.getD (.idx 0)) = true

theorem Known.accepted {known : List Nat} (all : Known operations names values known) (n : Nat)
    (passes : refused operations known (.inr n) = false) :
    avoids (among operations names) (values[n]?.getD (.idx 0)) = true :=
  all n (List.contains_iff_mem.mp (Eq.mp (Bool.not_eq_false' _) passes))

theorem satisfies_of_assumable {known : List Nat} (all : Known operations names values known) {t : SchemeTree}
    (depth : Nat) (passes : assumable claimed operations known t = true) :
    satisfies claimed (among operations names) (instanceOf sorts values depth t) = true := by
  cases t with
  | idx i => exact (Bool.false_ne_true passes).elim
  | node k fields =>
      cases k with
      | inr n => exact (Bool.false_ne_true passes).elim
      | inl k =>
          cases k with
          | judgment i ss =>
              change (claimed i).holds (among operations names)
                (fillFields (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) depth fields) = true
              unfold assumable at passes
              dsimp only at passes
              cases same : claimed i with
              | nothing => rfl
              | never => rw [same] at passes; exact (Bool.false_ne_true passes).elim
              | implies given found =>
                  rw [same] at passes
                  exact Claimed.holds_implies.mpr fun _ =>
                    avoidsAt_fill (among_upper sorts) all.accepted depth passes
          | _ => exact (Bool.false_ne_true passes).elim

/-- **If a premise holds, then there is an answer, and what it adds is right.** -/
theorem learn_right {known : List Nat} (all : Known operations names values known) {a : PremiseCode}
    {Γ : List SortCode} {hs : List Tree} (given : ∀ h ∈ hs, satisfies claimed (among operations names) h = true)
    (holds : Respected claimed (among operations names) (a.sequent sorts values Γ hs)) :
    ∃ more, learn claimed operations known a = some more ∧ Known operations names values more := by
  unfold learn
  cases assumed : a.hypotheses.all (assumable claimed operations known) with
  | false => exact ⟨known, rfl, all⟩
  | true =>
      have concluded : satisfies claimed (among operations names)
          (instanceOf sorts values a.binders.length a.judgment) = true :=
        holds fun h mem => by
          rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨g, inside, rfl⟩ := List.mem_map.mp mem
            exact satisfies_of_assumable all _ (List.all_eq_true.mp assumed g inside)
          · obtain ⟨g, inside, rfl⟩ := List.mem_map.mp mem
            exact (satisfies_lift _ g).trans (given g inside)
      rw [Bool.cond_true]
      generalize a.judgment = t at concluded ⊢
      cases t with
      | idx i => exact ⟨known, rfl, all⟩
      | node k fields =>
          cases k with
          | inr n => exact ⟨known, rfl, all⟩
          | inl k =>
              cases k with
              | judgment i ss =>
                  change (claimed i).holds (among operations names)
                    (fillFields (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) _ fields) = true at concluded
                  dsimp only
                  cases same : claimed i with
                  | nothing => exact ⟨known, rfl, all⟩
                  | never => rw [same] at concluded; exact (Bool.false_ne_true concluded).elim
                  | implies places found =>
                      rw [same] at concluded
                      dsimp only
                      cases passes : avoidsAt (refused operations known) places fields with
                      | false => exact ⟨known, rfl, all⟩
                      | true =>
                          have there := Claimed.holds_implies.mp concluded
                            (avoidsAt_fill (among_upper sorts) all.accepted _ passes)
                          rw [showsAt_of_fill (among_lower sorts) _ there]
                          exact ⟨_, rfl, fun n mem => (List.mem_append.mp mem).elim (avoids_of_fillAt _ there n)
                            (all n)⟩
              | _ => exact ⟨known, rfl, all⟩

theorem learnFrom_right {Γ : List SortCode} {hs : List Tree}
    (given : ∀ h ∈ hs, satisfies claimed (among operations names) h = true) : ∀ {premises : List PremiseCode},
      (∀ a ∈ premises, Respected claimed (among operations names) (a.sequent sorts values Γ hs)) →
        ∀ {known : List Nat}, Known operations names values known →
          ∃ more, learnFrom claimed operations premises known = some more ∧ Known operations names values more
  | [], _, known, all => ⟨known, rfl, all⟩
  | a :: premises, holds, known, all => by
      obtain ⟨more, first, all⟩ := learn_right all given (holds a List.mem_cons_self)
      obtain ⟨last, others, all⟩ := learnFrom_right given (fun a mem => holds a (List.mem_cons_of_mem _ mem)) all
      exact ⟨last, by rw [learnFrom, first, Option.bind_some, others], all⟩
end Right
end Claimed

section Kept
variable {claimed : Nat → Claimed} {operations : List Nat} {c : InferenceCode}

/-- **An inference that passes the test keeps the claims**, for every set of names. -/
theorem keeps_of_keepsClaims (names : Nat → Bool) (passes : c.keepsClaims claimed operations = true) :
    c.Keeps (Respected claimed (among operations names)) := by
  intro sorts values Γ hs holds given
  change satisfies claimed (among operations names) (instanceOf sorts values 0 c.conclusion) = true
  have each : ∀ a ∈ (List.replicate c.premises.length c.premises).flatten,
      Respected claimed (among operations names) (a.sequent sorts values Γ hs) := by
    intro a mem
    obtain ⟨l, inside, mem⟩ := List.mem_flatten.mp mem
    exact holds a (List.eq_of_mem_replicate inside ▸ mem)
  unfold InferenceCode.keepsClaims at passes
  generalize c.conclusion = t at passes ⊢
  cases t with
  | idx i => exact (Bool.false_ne_true passes).elim
  | node k fields =>
      cases k with
      | inr n => exact (Bool.false_ne_true passes).elim
      | inl k =>
          cases k with
          | judgment i ss =>
              change (claimed i).holds (among operations names)
                (fillFields (HeadCode.subst sorts) (fun n => values[n]?.getD (.idx 0)) 0 fields) = true
              dsimp only at passes
              cases same : claimed i with
              | nothing => rfl
              | never =>
                  rw [same] at passes
                  obtain ⟨more, there, _⟩ := Claimed.learnFrom_right given each (known := [])
                    fun _ none => (List.not_mem_nil none).elim
                  dsimp only at passes
                  rw [there] at passes
                  exact (Bool.false_ne_true passes).elim
              | implies places found =>
                  rw [same] at passes
                  refine Claimed.holds_implies.mpr fun before => ?_
                  obtain ⟨more, there, all⟩ := Claimed.learnFrom_right given each (avoids_of_fillAt 0 before)
                  dsimp only at passes
                  rw [there] at passes
                  exact avoidsAt_fill (among_upper sorts) all.accepted 0 passes
          | _ => exact (Bool.false_ne_true passes).elim

/-- An inference keeps the claims if nothing is claimed about its conclusion. -/
theorem keeps_of_nothing {bad : HeadCode → Bool} {i : Nat} (states : judgmentOf c.conclusion = some i)
    (nothing : claimed i = .nothing) :
    c.Keeps (Respected claimed bad) := by
  intro sorts values Γ hs _ _
  change satisfies claimed bad (instanceOf sorts values 0 c.conclusion) = true
  generalize c.conclusion = t at states ⊢
  cases t with
  | idx i => rfl
  | node k fields =>
      cases k with
      | inr n => exact (Option.some_ne_none i states.symm).elim
      | inl k =>
          cases k with
          | judgment j ss =>
              obtain rfl : j = i := Option.some.inj states
              change (claimed j).holds bad _ = true
              rw [nothing]
              rfl
          | _ => rfl
end Kept

/-! ## An imported text -/

section Closed
variable {H : Sorts} {cs : Schemes H Constructor} {decl tests : Schemes H Relation} {N : Numbers H cs decl tests}
  {V : Type} {X : Places V} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}

/-- A closed judgment has the same tree in every context. -/
theorem code_closed (Γ : List (Ty H V)) (j : ClosedJudgment (table decl tests) B) :
    codeJudgment N X M (everywhere Γ j) = codeJudgment N X M j :=
  congrArg (fun t : RecordedProofs.Tree (table decl tests) B => (.node (codeSite N X.number t.1)
    (mapFieldHeads (codeHead N X.number M.number) t.2) : Tree)) (tree_everywhere Γ j)
end Closed

section Imported
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations)
open FamilyFormation (Reading readings Instances DerivesWith EqualityLaw reconstructed)
open FamilyImports (Embedding)
open Mettapedia.OSLF.Binding.CommonABT (Translation)
open ParametricSource (objects)

variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} {F : FormerPlaces K}
  {E : Embedding h d k} {V : Type} {X : Places V}

section
variable {B : Frame (objects k V)} {M : Places B.Names} {P : SequentCode → Prop}

set_option smartUnfolding false in
/-- **A set that is given in numbers is closed under an imported text**, if it keeps the inferences of the text and the
laws of equality. -/
theorem closed_imported_of_keeps {rs : List (Reading d)} (read : readings d = .ok rs)
    (assumed : ∀ Γ hs, ∀ t ∈ hs, P ⟨Γ, hs, t⟩) (kept : ∀ r ∈ rs, (codeLogic F E r).Keeps P)
    (laws : ∀ x, (codeLaw F E (equationsOf k) x (.parameters x.names) (.sides x)).Keeps P) :
    (E.logic.within E.declared).Closed B
      fun q => P (codeSequent X M (provedNumbers F k.constructors k.judgments) (allProved q)) := by
  have closed : (E.recorded k).Closed B
      fun q => P (codeSequent X M (provedNumbers F k.constructors k.judgments) q) := by
    refine closed_of_keeps (K := E.recorded k) (c := Sum.elim (fun s => codeLogic F E s.reading) fun x =>
      codeLaw F E (equationsOf k) x (.parameters x.names) (.sides x)) ?_ assumed ?_
    · rintro (s | x)
      · exact ⟨.parameters s.reading.names, (Places.fin s.reading.scope.context.length).toListed, rfl⟩
      · exact ⟨.parameters x.names, .sides x, rfl⟩
    · rintro (s | x)
      · exact kept _ ((reading_mem read _).mpr ⟨s, rfl⟩)
      · exact laws x
  have joined := ((E.logic.within E.declared).joined (equationsOf k)).closed_proving _ |>.mp
    ((E.logic.closed_recording_within (equationsOf k) E.declared).mp closed)
  exact (((E.logic.within E.declared).closed_joined (equationsOf k) _).mp joined).1
end

variable {B₀ : Frame (objects d V)} [DecidableEq V] {claimed : Nat → Claimed} {operations : List Nat}

set_option smartUnfolding false in
/-- **What a text derives satisfies the claims, if the lines do**, for every set of names. The text is imported into a
longer one. The claims are about the judgments of the text, with their numbers in the longer one, and not about
equations. The test is made on the inferences in these numbers. -/
theorem respected_of_derived (fit : fits d = true) {rs : List (Reading d)} (read : readings d = .ok rs)
    (equations : ∀ c, claimed (k.judgments.length + claimNumber c) = .nothing)
    (passes : ∀ r ∈ rs, (codeLogic F E r).keepsClaims claimed operations = true) (names : Nat → Bool)
    (M : Places (movedFrame E.withSplices B₀).Names) (C₀ : GuardedPremises.Interpretation B₀)
    {A : ClosedJudgment (table (declared d.judgments) (claims H)) B₀ → Prop}
    (lines : ∀ j, A j → satisfies claimed (among operations names)
      (codeJudgment (provedNumbers F k.constructors k.judgments) X M
        (plain ((E.declared.withTests (claims K)).judgment (inKernel E j)))) = true)
    {q : Query (table (declared d.judgments) (claims H)) B₀}
    (derived : DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A) q) :
    Respected claimed (among operations names)
      (codeSequent X M (provedNumbers F k.constructors k.judgments) (allProved (kernelSequent E q))) := by
  obtain ⟨C⟩ := exists_interpretation (movedFrame E.withSplices B₀)
  let D : Query (table (declared k.judgments) (claims K)) (movedFrame E.withSplices B₀) → Prop := fun q =>
    Respected claimed (among operations names)
      (codeSequent X M (provedNumbers F k.constructors k.judgments) (allProved q))
  have closed : (E.logic.within E.declared).Closed (movedFrame E.withSplices B₀) D :=
    closed_imported_of_keeps read (fun _ _ t mem given => given t mem)
      (fun r mem => keeps_of_keepsClaims names (passes r mem))
      fun x => keeps_of_nothing (judgmentOf_code _ _ _ _) (equations ((equationsOf k).conclusion x).head.index)
  have laws : (equality.instances (declared k.judgments)).Holds D := by
    rintro _ _ @⟨Γ, hs, ps, j, law⟩ - -
    change (claimed (k.judgments.length + claimNumber j.head.index)).holds (among operations names) _ = true
    rw [equations]
    rfl
  have known : (Lines fun i => ∃ j, A j ∧ (E.declared.withTests (claims K)).judgment (inKernel E j) = i).Holds D := by
    rintro _ _ @⟨Γ, hs, i, line⟩ - -
    obtain ⟨j, line, rfl⟩ := line
    exact (congrArg (fun t => satisfies claimed (among operations names) t = true) (code_closed Γ (plain _))).mpr
      (lines j line)
  have image := image_enlarged E.withSplices (decl := declared d.judgments) (tests := claims H) q.hypotheses
    q.conclusion
  refine Along.derivesWith_along (carries_into E.withSplices B₀ (pageOf d)) (C' := C)
    (I' := equality.instances _ ⊔ Lines (kernelLines E A)) (fun D' holds => ?_) image
    ((derived_iff fit C₀ q).mpr derived) (fun q => D ((E.declared.withTests (claims K)).sequent q))
    ((E.logic.closed_logic _ C _).mpr (E.logic.closed_within E.declared closed))
    ((Instances.holds_sup _ _ _).mpr
      ⟨E.declared.laws_sequent laws, E.declared.lines_sequent (fun j line => ?_) known⟩)
  · obtain ⟨first, second⟩ := (Instances.holds_sup _ _ _).mp holds
    refine (Instances.holds_sup _ _ _).mpr ⟨Along.holds_pulled (Along.equality_along (fun _ _ => rfl)
      (Translation.strict_uniform _)) D' first, Along.lines_pulled (fun j line => ?_) D' second⟩
    exact ⟨_, ⟨j, line, rfl⟩, tree_enlarged E.withSplices j⟩
  · obtain ⟨i, there, rfl⟩ := line
    exact ⟨i, there, rfl⟩
end Imported

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
