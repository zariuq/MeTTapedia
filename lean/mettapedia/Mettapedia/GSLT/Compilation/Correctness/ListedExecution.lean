module

public import Mettapedia.GSLT.Compilation.Correctness.ListedCalls
public import Mettapedia.GSLT.Compilation.Correctness.FairExecution
public import Mettapedia.GSLT.Compilation.Correctness.DirectCallSearch
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepInputAgreement
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepWitnessEquality

/-!
# Context descent and finite paths with listed presentations

A context frame remembers the request before the input choice, and
the candidate after the result choice. Its child may have a different
source and target. The original witness can be reconstructed for
every selection of context sites.

The same listings are used at each depth. Equation exploration grows
independently through the recursive conditional laws. The interpreter
uses the same schematic assignment at all uses of a request.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ListedExecution

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open ScopedContexts
open ScopedPremiseCorrespondence (answer)
open ScopedPremiseCorrespondence.ToTransform (Image translate)
open PresentedCalls (code Present)
open PresentedCalls.Machine (interpreter)
open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)

variable (present : Present) {n : Nat} (image : Image n)
variable (env : Engine.RelationEnv) (lang : LanguageDef.Source)

def executes : Computation :=
  fun s w t => CallFirings.Returns (interpreter present image) (.inl s) (answer (w,t))

def frame : Context :=
  fun p s a b t => ∃ request, Place image p s request t ∧
    a ∈ present request ∧ p.candidate ∈ present b

theorem layer (p : Layer) (s t : Pattern) (w : Witness) :
    executes present (code env lang) s (p.fill w) t ↔
      ∃ a b, frame present (code env lang) p s a b t ∧
        executes present (code env lang) a w b := by
  simp only [executes,PresentedCalls.Machine.returns_iff,Layer.fill,frame,place_iff_at env lang .schematic]
  constructor
  · intro valid
    cases valid with
    | @presentedRule _ _ _ _ r _ _ _ found input premises result =>
      generalize ps : r.premises = decls at premises
      cases premises with
      | presentedCons first later =>
        cases later
        cases first with
        | presentedStep ends moved before child after matched merged =>
          exact ⟨_,_,⟨_,⟨_,found,input,⟨_,_,_,ps,ends,moved,matched,merged⟩,result⟩,before,after⟩,child⟩
  · rintro ⟨a,b,⟨request,⟨r,found,input,⟨prem,left,right,ps,ends,moved,matched,merged⟩,result⟩,
      before,after⟩,child⟩
    refine .presentedRule found input ?_ result
    rw [ps]
    exact .presentedCons (.presentedStep ends moved before child after matched merged) (.presentedNil _)

variable (select : Nat → Bool)

def focus : Computation := Focused select (executes present image) (frame present image)

theorem focus_iff (s t : Pattern) (w : Witness) :
    focus present (code env lang) select s w t ↔ StepValid env lang s w t (.presented present) :=
  (ScopedContexts.focus_iff select (layer present env lang) s t w).trans
    (PresentedCalls.Machine.returns_iff present env lang s t w)

theorem lift {s t : Pattern} {w : Witness} (choose : Nat → Bool)
    (related : ∀ a b, b ∈ present a → Equivalent env lang a b)
    (h : focus present (code env lang) select s w t) :
    Focused choose (converted (equivalentSetoid env lang) (code env lang))
      (modulo (equivalentSetoid env lang) (code env lang)) s w t :=
  (modulo_iff_at env lang choose .schematic _ s t w).mpr
    (stepValid_equational_of_presented (theory := equivalentSetoid env lang) related w
      ((focus_iff present env lang select s t w).mp h))

/-- The ordered fixed-input loop is an alternative implementation
where every reachable request supplies the same assignments in both
readings. This compares the same witness, including returned bindings. -/
theorem fixed_iff {Q : Pattern → Prop}
    (first : Inputs.CompatibleOn Q env lang .literal .schematic (.presented present))
    (second : Inputs.CompatibleOn Q env lang .schematic .literal (.presented present))
    {s : Pattern} (inside : Q s) (t : Pattern) (w : Witness) :
    CallFirings.Returns (ListedCalls.interpreter present (translate env lang))
      (ListedCalls.root s) (ListedCalls.output (w,t)) ↔ focus present (code env lang) select s w t :=
  (ListedCalls.returns_iff present env lang s t w).trans
    ((Inputs.valid_on first second inside w).trans (focus_iff present env lang select s t w).symm)

/-- A singleton list at each boundary implements an ordinary call,
even for a request whose input must be generated. -/
theorem unchanged (s t : Pattern) (w : Witness) :
    focus PresentedCalls.unchanged (code env lang) select s w t ↔ StepValid env lang s w t :=
  (focus_iff _ env lang select s t w).trans PresentedCalls.unchanged_iff

abbrev source := atPolicy env lang (.presented present)

def edge (s t : Pattern) := ∃ w, focus present image select s w t

def Move (s t : Pattern) :=
  let lib := compile env lang
  edge present lib.image select s t ∨ ConditionalExecution.conversion lib s t

theorem move_iff (s t : Pattern) :
    Move present env lang select s t ↔ StepWith (.presented present) env lang s t ∨ Equivalent env lang s t :=
  or_congr (exists_congr fun w => focus_iff present env lang select s t w)
    (ConditionalExecution.conversion_iff env lang .schematic s t)

def Run := Relation.ReflTransGen (Move present env lang select)

theorem run_iff (x y : Pattern) :
    Run present env lang select x y ↔ (source present env lang).closure.Step x y :=
  paths_iff_at env lang (.presented present) (move_iff present env lang select) x y

#print axioms focus_iff
#print axioms fixed_iff
#print axioms unchanged
#print axioms lift
#print axioms run_iff

/-- Forget the witnesses only at the observation boundary. -/
def endpoints (depth : Nat) (s : Pattern) (hints : List Pattern := []) : List Pattern :=
  (PresentedCalls.explore image present hints depth s).map Prod.snd

theorem endpoints_exact (s : Pattern) (hints : List Pattern) :
    Enumerates (fun d => endpoints present (code env lang) d s hints)
      (StepWith (.presented present) env lang s) := by
  constructor
  · intro n t seen
    obtain ⟨⟨w,t⟩,found,rfl⟩ := List.mem_map.mp seen
    exact ⟨w,PresentedCalls.explore_sound present hints env lang n _ _ _ found⟩
  · rintro t ⟨w,good⟩
    refine ⟨PresentedCalls.depth w + 1,fun n le => ?_⟩
    exact List.mem_map.mpr ⟨_,PresentedCalls.explore_from present hints env lang good le,rfl⟩

variable (hints : List Pattern)

def next (n : Nat) (s : Pattern) :=
  endpoints present (code env lang) n s hints ++
    ConditionalSearch.representatives hints env lang n s

def paths := boundedEndpoints (next present env lang hints)

theorem paths_exact (x : Pattern) :
    Enumerates (fun b => paths present env lang hints b x)
      ((source present env lang).closure.Step x) := by
  let root := fun s t => StepWith (.presented present) env lang s t ∨ Equivalent env lang s t
  have one (a : Pattern) : Enumerates (fun n => next present env lang hints n a) (root a) := by
    have e := ConditionalSearch.representatives_exact hints env lang a
    have r := endpoints_exact present env lang a hints
    constructor
    · intro b t hit
      exact (List.mem_append.mp hit).imp (r.sound b t) (e.sound b t)
    · rintro b (fire|eq)
      · obtain ⟨n,h⟩ := r.complete b fire
        exact ⟨n,fun k le => List.mem_append.mpr (.inl (h k le))⟩
      · obtain ⟨n,h⟩ := e.complete b eq
        exact ⟨n,fun k le => List.mem_append.mpr (.inr (h k le))⟩
  have reach := endpoints_enumerate (next := next present env lang hints) (step := root) one x
  have exactAt (y : Pattern) :=
    paths_iff_at env lang (.presented present) (R := root) (fun _ _ => Iff.rfl) x y
  exact ⟨fun b y h => (exactAt y).mp (reach.sound b y h),
    fun y h => reach.complete y ((exactAt y).mpr h)⟩

theorem eventual (x y : Pattern) :
    Run present env lang select x y ↔ ∃ n, ∀ b ≥ n, y ∈ paths present env lang hints b x :=
  (run_iff present env lang select x y).trans ((paths_exact present env lang hints x).eventually y)

#print axioms eventual

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)
open CallConversion.Examples (first second)

def small := LanguageDef.Source.ofRows "Choices" [] [] [] [first,second]
abbrev noFacts := Engine.RelationEnv.empty

def two (x : Pattern) : List Pattern :=
  if x = atom "A" then [atom "E", atom "B", atom "B"] else [x]

def chained (x : Pattern) : List Pattern :=
  if x = atom "A" then [atom "E"] else if x = atom "E" then [atom "B"] else [x]

theorem repeated :
    endpoints two (code noFacts small) 2 (atom "Ask") = [atom "Done",atom "Done"] := by
  decide +kernel

theorem no_chain :
    ¬ StepWith (.presented chained) noFacts small (atom "Ask") (atom "Done") := by
  have enough : PresentedCalls.enough (code noFacts small) chained [] 2 (atom "Ask") := by decide +kernel
  have none : PresentedCalls.explore (code noFacts small) chained [] 2 (atom "Ask") = [] := by decide +kernel
  rintro ⟨w,h⟩
  have member := PresentedCalls.explore_complete _ _ _ _ enough h
  simp [none] at member

#print axioms repeated
#print axioms no_chain

end Examples

/-!
## Recovering equational witnesses from lists of presentations

At a child step the equational witness records an intermediate
candidate. The output matcher may see a further presentation of it.
A finite listed call records the value actually inspected. To recover
every original witness, list the possible intermediate representatives
at each child. The caller, ordered premises, match and final bindings
remain fixed. Each choice is checked against the same equation theory.

If the lists eventually contain every equivalent presentation, each
equational proof is realized by one fixed listed witness at every
sufficiently large level. No finite list needs to be closed under
composition or inversion.
-/

section Recovery

open PresentedCalls (explore)

mutual
def variants (list : Present) : Witness → List Witness
  | .rule i bs ws => (selections list ws).map (Witness.rule i bs)
  | .base bs => [.base bs]
  | .premiseStep w shown matched final =>
    (variants list w).flatMap fun child =>
      (list shown).map fun middle => Witness.premiseStep child middle matched final
  | .forAll ws => (selections list ws).map Witness.forAll

def selections (list : Present) : List Witness → List (List Witness)
  | [] => [[]]
  | w::ws => (variants list w).flatMap fun child => (selections list ws).map (child :: ·)
end

variable {E : Engine.RelationEnv} {L : LanguageDef.Source} {T : Setoid Pattern}
    {list : Present}

mutual
theorem sound_step (right : ∀ a b, b ∈ list a → T.r a b) :
    ∀ (v : Witness) {w : Witness} {s t : Pattern},
      StepValid E L s v t (.presented list) → w ∈ variants list v →
        StepValid E L s w t (.equational T)
  | .rule _ _ vs, _, _, _, valid, member => by
    obtain ⟨ws,hit,rfl⟩ := List.mem_map.mp member
    cases valid with
    | presentedRule found matched premises reduced =>
      exact .equationalRule found matched (sound_premises right vs premises hit) reduced
  | .base _, _, _, _, valid, _ => by cases valid
  | .premiseStep .., _, _, _, valid, _ => by cases valid
  | .forAll _, _, _, _, valid, _ => by cases valid

theorem sound_premise (right : ∀ a b, b ∈ list a → T.r a b) :
    ∀ (v : Witness) {w : Witness} {f : Frame} {bs out : Bindings} {p : Premise},
      PremiseValid E L f bs p v out (.presented list) → w ∈ variants list v →
        PremiseValid E L f bs p w out (.equational T)
  | .base _, _, _, _, _, _, valid, member => by
    obtain rfl := List.mem_singleton.mp member
    exact premiseValid_equational_of_presented right _ valid
  | .premiseStep v shown matched final, _, _, _, _, _, valid, member => by
    obtain ⟨child,hit,last⟩ := List.mem_flatMap.mp member
    obtain ⟨middle,seen,rfl⟩ := List.mem_map.mp last
    cases valid with
    | presentedStep ends moved before fired after found merged =>
      have change := right shown middle seen
      exact .equationalStep ends moved (right _ _ before) (sound_step right v fired hit)
        (T.iseqv.trans (right _ _ after) change) ⟨shown,T.iseqv.symm change,found⟩ merged
  | .forAll vs, _, _, _, _, _, valid, member => by
    obtain ⟨ws,hit,rfl⟩ := List.mem_map.mp member
    cases valid with
    | presentedForAll values bodies => exact .equationalForAll values (sound_each right vs bodies hit)
  | .rule .., _, _, _, _, _, valid, _ => by cases valid

theorem sound_premises (right : ∀ a b, b ∈ list a → T.r a b) :
    ∀ (vs : List Witness) {ws : List Witness} {f : Frame} {bs out : Bindings} {ps : List Premise},
      PremisesValid E L f bs ps vs out (.presented list) → ws ∈ selections list vs →
        PremisesValid E L f bs ps ws out (.equational T)
  | [], _, _, _, _, _, valid, member => by
    obtain rfl := List.mem_singleton.mp member
    cases valid
    exact .equationalNil _
  | v::vs, _, _, _, _, _, valid, member => by
    obtain ⟨w,hit,rest⟩ := List.mem_flatMap.mp member
    obtain ⟨ws,tail,rfl⟩ := List.mem_map.mp rest
    cases valid with
    | presentedCons first later =>
      exact .equationalCons (sound_premise right v first hit) (sound_premises right vs later tail)

theorem sound_each (right : ∀ a b, b ∈ list a → T.r a b) :
    ∀ (vs : List Witness) {ws : List Witness} {f : Frame} {bs : Bindings}
      {x : String} {p : Premise} {terms : List Pattern},
      ForAllValid E L f bs x p terms vs (.presented list) → ws ∈ selections list vs →
        ForAllValid E L f bs x p terms ws (.equational T)
  | [], _, _, _, _, _, _, valid, member => by
    obtain rfl := List.mem_singleton.mp member
    cases valid
    exact .equationalNil
  | v::vs, _, _, _, _, _, _, valid, member => by
    obtain ⟨w,hit,rest⟩ := List.mem_flatMap.mp member
    obtain ⟨ws,tail,rfl⟩ := List.mem_map.mp rest
    cases valid with
    | presentedCons first later =>
      exact .equationalCons (sound_premise right v first hit) (sound_each right vs later tail)
end

#print axioms sound_step

variable {supply : ScopedSearch.Supply}

/-- Sufficiently large lists present each member of each tuple
independently. The actual provider call is unchanged. -/
theorem present_tuple (cover : ∀ a, Enumerates (fun n => supply n a) (T.r a))
    {bs out : Bindings} {name : String} {args : List Pattern} {scope : Option Frame}
    (h : PresentedQuery T E L bs name args out scope) :
    ∃ k, ∀ n ≥ k, out ∈ presentedQueryStep (supply n) E L bs name args scope := by
  obtain ⟨raw,given,shown,each,more,matched,merged⟩ := h
  obtain ⟨k,ready⟩ := ScopedSearch.fields_complete cover each
  exact ⟨k,fun n le => List.mem_flatMap.mpr ⟨_,given,List.mem_flatMap.mpr
    ⟨_,ready n le,List.mem_filterMap.mpr ⟨_,matched,merged⟩⟩⟩⟩

mutual
theorem display_step (cover : ∀ a, Enumerates (fun n => supply n a) (T.r a)) :
    ∀ (w : Witness) {s t : Pattern}, StepValid E L s w t (.equational T) →
      ∃ v k, ∀ n ≥ k, StepValid E L s v t (.presented (supply n)) ∧ w ∈ variants (supply n) v
  | .rule i bs ws, _, _, valid => by
    cases valid with
    | equationalRule found matched premises reduced =>
      obtain ⟨vs,k,ready⟩ := display_premises cover ws premises
      exact ⟨.rule i bs vs,k,fun n le =>
        ⟨.presentedRule found matched (ready n le).1 reduced,List.mem_map.mpr ⟨_,(ready n le).2,rfl⟩⟩⟩
  | .base _, _, _, valid => by cases valid
  | .premiseStep .., _, _, valid => by cases valid
  | .forAll _, _, _, valid => by cases valid

theorem display_premise (cover : ∀ a, Enumerates (fun n => supply n a) (T.r a)) :
    ∀ (w : Witness) {f : Frame} {bs out : Bindings} {p : Premise},
      PremiseValid E L f bs p w out (.equational T) →
      ∃ v k, ∀ n ≥ k, PremiseValid E L f bs p v out (.presented (supply n)) ∧ w ∈ variants (supply n) v
  | .base out, _, _, _, _, valid => by
    cases valid with
    | equationalFreshness seen =>
      exact ⟨.base out,0,fun _ _ => ⟨.presentedFreshness seen,List.mem_singleton_self _⟩⟩
    | equationalQuery given =>
      obtain ⟨k,ready⟩ := present_tuple cover given
      exact ⟨.base out,k,fun n le => ⟨.presentedQuery (ready n le),List.mem_singleton_self _⟩⟩
  | .premiseStep w middle matched final, _, _, _, _, valid => by
    cases valid with
    | equationalStep ends moved before fired after choice merged =>
      obtain ⟨shown,eq,found⟩ := choice
      obtain ⟨v,k,child⟩ := display_step cover w fired
      obtain ⟨i,left⟩ := (cover _).complete _ before
      obtain ⟨j,result⟩ := (cover _).complete _ (T.iseqv.trans after eq)
      obtain ⟨l,candidate⟩ := (cover _).complete _ (T.iseqv.symm eq)
      refine ⟨.premiseStep v shown matched final, max (max i j) (max k l),?_⟩
      intro n enough
      obtain ⟨checked,same⟩ := child n (by omega)
      exact ⟨.presentedStep ends moved (left n (by omega)) checked (result n (by omega)) found merged,
        List.mem_flatMap.mpr ⟨_,same,List.mem_map.mpr ⟨_,candidate n (by omega),rfl⟩⟩⟩
  | .forAll ws, _, _, _, _, valid => by
    cases valid with
    | equationalForAll values bodies =>
      obtain ⟨vs,k,ready⟩ := display_each cover ws bodies
      exact ⟨.forAll vs,k,fun n le =>
        ⟨.presentedForAll values (ready n le).1,List.mem_map.mpr ⟨_,(ready n le).2,rfl⟩⟩⟩
  | .rule .., _, _, _, _, valid => by cases valid

theorem display_premises (cover : ∀ a, Enumerates (fun n => supply n a) (T.r a)) :
    ∀ (ws : List Witness) {f : Frame} {bs out : Bindings} {ps : List Premise},
      PremisesValid E L f bs ps ws out (.equational T) →
      ∃ vs k, ∀ n ≥ k, PremisesValid E L f bs ps vs out (.presented (supply n)) ∧
        ws ∈ selections (supply n) vs
  | [], _, _, _, _, valid => by
    cases valid
    exact ⟨[],0,fun _ _ => ⟨.presentedNil _,List.mem_singleton_self _⟩⟩
  | w::ws, _, _, _, _, valid => by
    cases valid with
    | equationalCons first later =>
      obtain ⟨v,i,one⟩ := display_premise cover w first
      obtain ⟨vs,j,rest⟩ := display_premises cover ws later
      refine ⟨v::vs,max i j,?_⟩
      intro n le
      obtain ⟨h,hw⟩ := one n (by omega)
      obtain ⟨hs,hws⟩ := rest n (by omega)
      exact ⟨.presentedCons h hs,List.mem_flatMap.mpr ⟨_,hw,List.mem_map.mpr ⟨_,hws,rfl⟩⟩⟩

theorem display_each (cover : ∀ a, Enumerates (fun n => supply n a) (T.r a)) :
    ∀ (ws : List Witness) {f : Frame} {bs : Bindings} {x : String} {p : Premise} {terms : List Pattern},
      ForAllValid E L f bs x p terms ws (.equational T) →
      ∃ vs k, ∀ n ≥ k, ForAllValid E L f bs x p terms vs (.presented (supply n)) ∧
        ws ∈ selections (supply n) vs
  | [], _, _, _, _, _, valid => by
    cases valid
    exact ⟨[],0,fun _ _ => ⟨.presentedNil,List.mem_singleton_self _⟩⟩
  | w::ws, _, _, _, _, _, valid => by
    cases valid with
    | equationalCons first later =>
      obtain ⟨v,i,one⟩ := display_premise cover w first
      obtain ⟨vs,j,rest⟩ := display_each cover ws later
      refine ⟨v::vs,max i j,?_⟩
      intro n le
      obtain ⟨h,hw⟩ := one n (by omega)
      obtain ⟨hs,hws⟩ := rest n (by omega)
      exact ⟨.presentedCons h hs,List.mem_flatMap.mpr ⟨_,hw,List.mem_map.mpr ⟨_,hws,rfl⟩⟩⟩
end

#print axioms display_step

local instance : DecidableEq Witness := witnessEq

/-- A rank bounds exploration, the listings of representatives and
the proposals for unbound inputs. The interpreter sees no rank. -/
def proofs (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (showing : ScopedSearch.Supply) (hints : List Pattern) (n : ℕ) (s : Pattern) :
    List (Witness × Pattern) :=
  ((explore (code env lang) (showing n) hints n s).flatMap fun p =>
    (variants (showing n) p.1).map (·,p.2)).eraseDups

theorem once (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (showing : ScopedSearch.Supply) (hints : List Pattern) (n : ℕ) (s : Pattern) :
    (proofs env lang showing hints n s).Nodup := List.nodup_eraseDups _

theorem proofs_exact (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (cover : ∀ a, Enumerates (fun n => supply n a) (T.r a)) (hints : List Pattern) (s : Pattern) :
    Enumerates (fun n => proofs env lang supply hints n s)
      (fun p => StepValid env lang s p.1 p.2 (.equational T)) := by
  constructor
  · rintro n ⟨w,t⟩ found
    obtain ⟨⟨v,u⟩,seen,read⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp found)
    obtain ⟨w',member,h⟩ := List.mem_map.mp read
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact sound_step (fun a => (cover a).sound n) v
      (PresentedCalls.explore_sound _ _ _ _ n s v u seen) member
  · rintro ⟨w,t⟩ valid
    obtain ⟨v,k,ready⟩ := display_step cover w valid
    refine ⟨max k (PresentedCalls.depth v + 1),fun n le => ?_⟩
    obtain ⟨displayed,variant⟩ := ready n (by omega)
    have seen := PresentedCalls.explore_from _ hints _ _ (n := n) displayed (by omega)
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,seen,List.mem_map.mpr ⟨_,variant,rfl⟩⟩)

abbrev declared (env : Engine.RelationEnv) (lang : LanguageDef.Source) (hints : List Pattern) :=
  proofs env lang (ConditionalSearch.representatives hints env lang) hints

theorem declared_iff (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (select : ℕ → Bool) (hints : List Pattern) (s t : Pattern) (w : Witness) :
    ConditionalExecution.contraction (ScopedContexts.compile env lang) select s w t ↔
      ∃ k, ∀ n ≥ k, (w,t) ∈ declared env lang hints n s := by
  exact (ConditionalExecution.contraction_iff env lang .schematic select s w t).trans
    ((proofs_exact env lang (ConditionalSearch.representatives_exact hints env lang) hints s).eventually (w,t))

/-- The receiving witness of the listed step is fixed once. Every
larger listing admits a firing with exactly that witness, including
the results of every nested query. -/
theorem finite_iff (env : Engine.RelationEnv) (lang : LanguageDef.Source)
    (select read : ℕ → Bool) (hints : List Pattern) (s t : Pattern) (w : Witness) :
    let showAt := ConditionalSearch.representatives hints env lang
    ConditionalExecution.contraction (ScopedContexts.compile env lang) select s w t ↔
      ∃ v k, ∀ n ≥ k, focus (showAt n) (code env lang) read s v t ∧ w ∈ variants (showAt n) v := by
  dsimp only
  rw [ConditionalExecution.contraction_iff]
  have supply := ConditionalSearch.representatives_exact hints env lang
  constructor
  · intro valid
    obtain ⟨v,k,ready⟩ := display_step supply w valid
    exact ⟨v,k,fun n le => ⟨(focus_iff _ _ _ _ _ _ _).mpr (ready n le).1,(ready n le).2⟩⟩
  · rintro ⟨v,k,ready⟩
    obtain ⟨valid,mem⟩ := ready k le_rfl
    exact sound_step (fun a => (supply a).sound k) v ((focus_iff _ _ _ _ _ _ _).mp valid) mem

#print axioms proofs_exact
#print axioms declared_iff
#print axioms finite_iff

namespace Examples

open ScopedPremiseCorrespondence.Controls (atom)

def emitA : RewriteRule := ⟨"Emit",[],[],atom "In",atom "A",none⟩
def expectB : RewriteRule :=
  ⟨"Expect",[],[.congruence (atom "In") (atom "B")],atom "Test",atom "Done",none⟩
def variantsLanguage := LanguageDef.Source.ofRows "Present" [] [] [CallConversion.Examples.aliasLaw] [emitA,expectB]
def receipt (s : String) : Witness :=
  .rule 1 [] [.premiseStep (.rule 0 [] []) (atom s) [] []]

/-- A list can offer A or B to the matcher. The matcher cannot
accept A literally while its schema asks for the closed term B. -/
theorem hidden (list : Present) :
    ¬ StepValid .empty variantsLanguage (atom "Test") (receipt "A") (atom "Done") (.presented list) := by
  intro valid
  cases valid with
  | @presentedRule _ _ _ _ r _ _ _ found input premises result =>
    change some expectB = some r at found
    cases found
    cases premises with
    | presentedCons one rest =>
      cases one with
      | presentedStep ends _ _ _ _ hit _ =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ends.symm)
        change [] ∈ ([] : List Bindings) at hit
        contradiction

def choices (s : Pattern) : List Pattern :=
  if s = atom "A" ∨ s = atom "B" then [atom "A",atom "B"] else [s]

theorem choices_sound (a b : Pattern) (h : b ∈ choices a) : Equivalent .empty variantsLanguage a b := by
  have E := (equivalentSetoid .empty variantsLanguage).iseqv
  have ab : Equivalent .empty variantsLanguage (atom "A") (atom "B") := by
    refine literal_inclusion _ _ ?_ (.rel _ _ (.inContext .hole (redex := atom "A")
      (contractum := atom "B") (.inl ?_)))
    · intro e mem
      obtain rfl := List.mem_singleton.mp mem
      rfl
    · exact .forward (equation := CallConversion.Examples.aliasLaw) (initial := []) (final := [])
        (List.mem_singleton_self _) (by decide +kernel) (by decide +kernel) (.nil _)
  unfold choices at h
  split at h
  · rename_i same
    rcases same with rfl|rfl <;> simp only [List.mem_cons,List.mem_nil_iff,or_false] at h <;>
      rcases h with rfl|rfl
    · exact E.refl _
    · exact ab
    · exact E.symm ab
    · exact E.refl _
  · obtain rfl := List.mem_singleton.mp h
    exact E.refl _

/-- The same listed execution recovers both original proof records
at this bound. Both give the same outer result. -/
theorem visible :
    let seen := proofs .empty variantsLanguage (fun _ => choices) [] 2 (atom "Test")
    (receipt "A",atom "Done") ∈ seen ∧ (receipt "B",atom "Done") ∈ seen ∧
      (receipt "In",atom "Done") ∉ seen := by decide +kernel

theorem recovered (select : ℕ → Bool) :
    ConditionalExecution.contraction (ScopedContexts.compile .empty variantsLanguage)
      select (atom "Test") (receipt "A") (atom "Done") := by
  apply (ConditionalExecution.contraction_iff _ _ _ _ _ _ _).mpr
  obtain ⟨⟨v,u⟩,seen,read⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp visible.1)
  obtain ⟨w,member,h⟩ := List.mem_map.mp read
  obtain ⟨eq,rfl⟩ := Prod.mk.inj h
  exact sound_step (T := equivalentSetoid .empty variantsLanguage) choices_sound v
    (PresentedCalls.explore_sound _ _ _ _ _ _ _ _ seen) (eq ▸ member)

#print axioms hidden
#print axioms visible
#print axioms recovered

end Examples

end Recovery

/-! ## Observing intermediate candidates

Map only the recorded candidate at each child. Rule sites, bindings,
matched replies, premise order and quantified occurrences remain visible.
An observer insensitive to the choice of an equivalent candidate can
read the finite step directly. An arbitrary proof observer needs all
the variants. -/

namespace Candidates

open PresentedCalls (explore)

mutual
def observe (classify : Pattern → Pattern) : Witness → Witness
  | .rule i bs ws => .rule i bs (children classify ws)
  | .base bs => .base bs
  | .premiseStep w shown matched final =>
    .premiseStep (observe classify w) (classify shown) matched final
  | .forAll ws => .forAll (children classify ws)

def children (classify : Pattern → Pattern) : List Witness → List Witness
  | [] => []
  | w::ws => observe classify w :: children classify ws
end

variable {classify : Pattern → Pattern} {list : Present} {T : Setoid Pattern}

mutual
theorem agree (same : ∀ a b, b ∈ list a → classify a = classify b) :
    ∀ v w, w ∈ variants list v → observe classify w = observe classify v
  | .base bs,_,hit => by obtain rfl := List.mem_singleton.mp hit; rfl
  | .rule i bs vs,_,hit => by
    obtain ⟨ws,ok,rfl⟩ := List.mem_map.mp hit
    exact congrArg (Witness.rule i bs) (agree_list same vs ws ok)
  | .premiseStep v a matched final,_,hit => by
    obtain ⟨w,ok,more⟩ := List.mem_flatMap.mp hit
    obtain ⟨b,eq,rfl⟩ := List.mem_map.mp more
    rw [observe,observe,agree same v w ok,same a b eq]
  | .forAll vs,_,hit => by
    obtain ⟨ws,ok,rfl⟩ := List.mem_map.mp hit
    exact congrArg Witness.forAll (agree_list same vs ws ok)

theorem agree_list (same : ∀ a b, b ∈ list a → classify a = classify b) :
    ∀ vs ws, ws ∈ selections list vs → children classify ws = children classify vs
  | [],_,hit => by obtain rfl := List.mem_singleton.mp hit; rfl
  | v::vs,_,hit => by
    obtain ⟨w,first,more⟩ := List.mem_flatMap.mp hit
    obtain ⟨ws,rest,rfl⟩ := List.mem_map.mp more
    rw [children,children,agree same v w first,agree_list same vs ws rest]
end

variable {supply : ScopedSearch.Supply}

mutual
theorem realize (all : ∀ a b, classify a = classify b → ∃ k, ∀ n ≥ k, b ∈ supply n a) :
    ∀ v w, observe classify w = observe classify v → ∃ k, ∀ n ≥ k, w ∈ variants (supply n) v
  | .base bs, w, h => by
    cases w <;> simp only [observe,reduceCtorEq,Witness.base.injEq] at h
    cases h
    exact ⟨0,fun _ _ => List.mem_singleton_self _⟩
  | .rule i bs vs, w, h => by
    cases w <;> simp only [observe,reduceCtorEq,Witness.rule.injEq] at h
    obtain ⟨rfl,rfl,eq⟩ := h
    obtain ⟨k,ready⟩ := realize_list all vs _ eq
    exact ⟨k,fun n le => List.mem_map.mpr ⟨_,ready n le,rfl⟩⟩
  | .premiseStep v a matched final, w, h => by
    cases w <;> simp only [observe,reduceCtorEq,Witness.premiseStep.injEq] at h
    obtain ⟨child,same,rfl,rfl⟩ := h
    obtain ⟨i,left⟩ := realize all v _ child
    obtain ⟨j,right⟩ := all _ _ same.symm
    exact ⟨max i j,fun n le => List.mem_flatMap.mpr ⟨_,left n (by omega),
      List.mem_map.mpr ⟨_,right n (by omega),rfl⟩⟩⟩
  | .forAll vs, w, h => by
    cases w <;> simp only [observe,reduceCtorEq,Witness.forAll.injEq] at h
    obtain ⟨k,ready⟩ := realize_list all vs _ h
    exact ⟨k,fun n le => List.mem_map.mpr ⟨_,ready n le,rfl⟩⟩

theorem realize_list (all : ∀ a b, classify a = classify b → ∃ k, ∀ n ≥ k, b ∈ supply n a) :
    ∀ vs ws, children classify ws = children classify vs → ∃ k, ∀ n ≥ k, ws ∈ selections (supply n) vs
  | [],ws,h => by
    cases ws <;> simp only [children,reduceCtorEq] at h
    exact ⟨0,fun _ _ => List.mem_singleton_self _⟩
  | v::vs,ws,h => by
    cases ws <;> simp only [children,reduceCtorEq,List.cons.injEq] at h
    obtain ⟨i,left⟩ := realize all v _ h.1
    obtain ⟨j,right⟩ := realize_list all vs _ h.2
    exact ⟨max i j,fun n le => List.mem_flatMap.mpr ⟨_,left n (by omega),
      List.mem_map.mpr ⟨_,right n (by omega),rfl⟩⟩⟩
end

theorem observation_iff (cover : ∀ a, Enumerates (fun n => supply n a) (T.r a))
    (law : ∀ a b, classify a = classify b ↔ T.r a b) (v w : Witness) :
    observe classify w = observe classify v ↔ ∃ k, ∀ n ≥ k, w ∈ variants (supply n) v := by
  constructor
  · exact realize (fun a b eq => (cover a).complete b ((law a b).mp eq)) v w
  · rintro ⟨k,ready⟩
    exact agree (fun a b hit => (law a b).mpr ((cover a).sound k b hit)) v w (ready k le_rfl)

#print axioms observation_iff

local instance : DecidableEq Witness := witnessEq

def records (E : Engine.RelationEnv) (L : LanguageDef.Source)
    (showing : ScopedSearch.Supply) (hints : List Pattern) (classify : Pattern → Pattern)
    (n : ℕ) (s : Pattern) : List (Witness × Pattern) :=
  ((explore (code E L) (showing n) hints n s).map fun p => (observe classify p.1,p.2)).eraseDups

/-- At this observation even a noninjective classifier is possible.
Intermediate variants are unnecessary if equivalent terms always have
the same image. All exposed match bindings are still retained. -/
theorem records_exact (E : Engine.RelationEnv) (L : LanguageDef.Source)
    (cover : ∀ a, Enumerates (fun n => supply n a) (T.r a))
    (invariant : ∀ a b, T.r a b → classify a = classify b)
    (hints : List Pattern) (s : Pattern) :
    Enumerates (fun n => records E L supply hints classify n s)
      (fun p => ∃ w, StepValid E L s w p.2 (.equational T) ∧ observe classify w = p.1) := by
  constructor
  · intro n p mem
    obtain ⟨⟨w,t⟩,seen,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp mem)
    exact ⟨w,stepValid_equational_of_presented (fun a => (cover a).sound n) w
      (PresentedCalls.explore_sound _ _ _ _ _ _ _ _ seen),rfl⟩
  · rintro ⟨view,t⟩ ⟨w,valid,rfl⟩
    obtain ⟨v,k,ready⟩ := display_step cover w valid
    refine ⟨max k (PresentedCalls.depth v + 1),fun n le => ?_⟩
    obtain ⟨displayed,variant⟩ := ready n (by omega)
    have seen := PresentedCalls.explore_from _ hints _ _ (n := n) displayed (by omega)
    have eq := agree (fun a b h => invariant a b ((cover a).sound n b h)) v w variant
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_,seen,Prod.ext eq.symm rfl⟩)

/-- The equation classes give such an observation for every theory.
Executable use requires a supplied classifier. -/
theorem has_classifier (T : Setoid Pattern) :
    ∃ c : Pattern → Pattern, ∀ a b, c a = c b ↔ T.r a b := by
  refine ⟨fun p => (Quotient.mk T p).out,fun a b => ⟨?_,?_⟩⟩
  · intro h
    apply Quotient.exact
    exact (Quotient.out_eq _).symm.trans ((congrArg (Quotient.mk T) h).trans (Quotient.out_eq _))
  · intro h
    exact congrArg Quotient.out (Quotient.sound h)

open Examples (receipt variantsLanguage choices_sound choices)
open ScopedPremiseCorrespondence.Controls (atom)

theorem split (invariant : ∀ a b, Equivalent .empty variantsLanguage a b → classify a = classify b) :
    receipt "A" ≠ receipt "B" ∧
      observe classify (receipt "A") = observe classify (receipt "B") ∧
      observe classify (receipt "A") ≠
        observe classify (.rule 2 [] [.premiseStep (.rule 0 [] []) (atom "A") [] []]) := by
  have eq := invariant (atom "A") (atom "B") (choices_sound _ _ (by decide +kernel))
  simp [receipt,observe,children,eq]
  decide +kernel

#print axioms records_exact
#print axioms has_classifier
#print axioms split

end Candidates

end Mettapedia.GSLT.Compilation.Correctness.ListedExecution
