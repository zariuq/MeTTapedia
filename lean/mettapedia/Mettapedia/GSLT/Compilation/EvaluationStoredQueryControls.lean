module

public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryRemoval
public import Mettapedia.GSLT.Compilation.EvaluationStoredQueryAdmission
public import Mettapedia.GSLT.Control.EvaluationObservationControls

/-! # Two joined premises with duplicate facts and repeated reads -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredQuery.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.QueryOccurrences (Fact Call)
open Control.AuthoredEvaluation (Machine)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph RuleDomains
open Publication (Store)
open EvaluationMetagraphValues (tree)
open GeneralFirstOrderProjection (FirstOrder)
open Uniform.OrderedMatching (isData isDataList)
open Mettapedia.GSLT.Control.AuthoredEvaluation (model boolLanguage)

def tt_ := Pattern.apply "True" []
def ff_ := Pattern.apply "False" []
def both (a b : Pattern) := Pattern.apply "And" [a,b]
def left := both (.fvar "x") ff_
def right := Pattern.fvar "z"
def queries : List Call := [("Edge",[.fvar "x",.fvar "y"]),("Edge",[.fvar "y",.fvar "z"])]
def rule : RewriteRule := { name := "ReachTwo", typeContext := [("x",.base "Exp"),("y",.base "Exp"),("z",.base "Exp")], premises := queries.map (fun q => .relationQuery q.1 q.2), left := left,right := right}
def schema := body rule queries
def language := {boolLanguage with «rewrites» := [rule]}
def machine : Machine := model language ⟨["True","False","Boom"],[⟨"And",[0]⟩]⟩
  (by decide_cbv) (by decide_cbv) (by decide_cbv) (by decide_cbv)
def ix : Fin machine.language.rewrites.length := ⟨0,by decide⟩

def edge (a b : Pattern) : Fact := ⟨"Edge",[a,b]⟩
def fs : FactTable Nat := ⟨[(1,edge tt_ tt_),(2,edge tt_ tt_),(3,edge ff_ ff_),(4,edge tt_ ff_)],by decide⟩
def tables : Tables Nat machine.language := ⟨⟨Fin.val,Fin.val_injective⟩,fs,by
  intro i; change Fin 1 at i; fin_cases i; decide⟩
def redex := both tt_ ff_
def whole := both redex tt_
def st : Store Nat := ⟨{0,1,2,3,4,10,11},fun o => match o with
  | 0 => tree schema.syntax
  | 1 | 2 => factTree (edge tt_ tt_)
  | 3 => factTree (edge ff_ ff_)
  | 4 => factTree (edge tt_ ff_)
  | _ => tree whole⟩

theorem support : IndexedQueryWitnesses.Supported rule queries := by
  constructor
  · exact .constructor _ _ (by simp [ff_,FirstOrder.metavariable,FirstOrder.constructor])
  · exact .metavariable _
  · intro q mem p inside; simp [queries] at mem; rcases mem with rfl | rfl <;> simp at inside <;> rcases inside with rfl | rfl <;> exact .metavariable _
  · rfl
  · rfl
  · intro q mem; simp [queries] at mem; rcases mem with rfl | rfl <;> decide

private theorem compiler : ∃ c, IndexedQueryCompiler.compile left right queries = some c :=
  Option.isSome_iff_exists.mp (by decide_cbv)

theorem data : ∀ f ∈ fs.facts, isDataList f.2 = true := by
  exact List.all_eq_true.mp (show fs.facts.all (fun f => isDataList f.2) = true by decide_cbv)

private theorem active : eligible tables st 10 whole = true := by
  apply (eligible_iff ..).mpr
  exact ⟨by decide,rfl,by intro i; change Fin 1 at i; fin_cases i; decide,by decide⟩

theorem held : fs.Held st := by
  intro x mem
  change x ∈ [_,_,_,_] at mem
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> exact (liveRead_iff ..).mpr ⟨by decide,rfl⟩

def word : List (List Nat × Pattern) :=
  [([0,0],tt_),([0,1],tt_),([0,3],ff_),([1,0],tt_),([1,1],tt_),([1,3],ff_),([3,2],ff_)]

theorem source_word : surviving fs st schema redex = word := by
  obtain ⟨prog,ok⟩ := compiler
  unfold schema
  rw [full_table fs st held data support ok (s := redex) (by decide_cbv)]
  decide_cbv

protected def reads (ids : List Nat) := (fs.atIndices ids).getD []
open Mettapedia.GSLT.Compilation.EvaluationStoredQuery.Controls (reads)
def offeredRow (pair : List Nat × Pattern) : Receipt Nat :=
  ⟨0,0,10,[0],schema,redex,pair.1,reads pair.1,pair.2,both pair.2 tt_⟩

private def slot_ : Control.Declaration.Slot Control.TermView.ofPattern := ⟨"And",0,[],[tt_]⟩
private theorem license_ : Control.Declaration.Licensed (d := machine.spec.declaration) slot_ :=
  ⟨rfl,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩
private def ctx : Mettapedia.Machines.Refocusing.Context machine.spec.declaration.signature () () := .cons .nil ⟨slot_,license_⟩
private def focus : machine.spec.declaration.signature.Redex () :=
  ⟨redex,(Control.Declaration.ready_iff (d := machine.spec.declaration) (t := redex)).mpr (by decide_cbv),by decide_cbv⟩
private theorem selected : machine.spec.declaration.decompose () whole = .redex ctx focus :=
  (machine.spec.declaration.unique machine.admitted.strategy.wellFormed ()).redex ctx focus

private theorem schemaAt : readSchema? tables st ix = some schema :=
  (readSchema_iff tables st ix queries (by rfl) schema).mpr ⟨rfl,(liveRead_iff ..).mpr ⟨by decide,rfl⟩⟩

theorem issued_word : issueOne machine tables st 10 whole ix = word.map offeredRow := by
  rw [issueOne,ite_eq_left active,selected,schemaAt]
  change offered (m := machine) tables st ix 10 ctx redex schema = _
  unfold offered
  rw [ite_eq_left (show isData redex = true by decide_cbv)]
  rw [show surviving tables.facts st schema redex = word from source_word]
  rfl

theorem physical_word (pair : List Nat × Pattern) (hit : pair ∈ word) :
    let r := offeredRow pair
    commit? machine tables st 10 whole ix r (fun _ => true) = some (r.updated st) ∧
      Interchange.Ready RuleDomains.ClosedValues.ground (Hosting.EvaluationContexts.licence machine.spec.declaration) [] st r.plan ∧
      RuleDomains.Fires (E := RuleSyntax.Extensions.identity.{0,0,0,0} RuleDomains.ClosedValues.ground)
        (.parts (Hosting.EvaluationContexts.licence machine.spec.declaration) (code (r.inputs.map Prod.snd) (tree r.redex) (tree r.answer)))
        RuleDomains.ClosedValues.ground (Interchange.state () [] st) (Interchange.state () ([] ++ Interchange.contribution RuleDomains.ClosedValues.ground
          (Hosting.EvaluationContexts.licence machine.spec.declaration) st r.plan.event) (r.updated st)) (fun _ => true) := by
  obtain ⟨c,ok⟩ := compiler
  have seen : offeredRow pair ∈ issueOne machine tables st 10 whole ix := issued_word ▸ List.mem_map_of_mem (f := offeredRow) hit
  apply (committed_firing_iff tables st 10 whole ix support ok data active _ _ rfl [] (fun _ mem => nomatch mem)).mp
  exact (issued_iff machine tables st 10 whole ix support ok data active _).mp seen

theorem repeated_read :
    (offeredRow ([0,0],tt_)).plan.event.selection.read = [.site (0,[]),.site (1,[]),.site (1,[])] := rfl
theorem distinct_duplicate :
    (offeredRow ([1,0],tt_)).plan.event.selection.read = [.site (0,[]),.site (2,[]),.site (1,[])] := rfl

theorem mixed_binding_rejected :
    commit? machine tables st 10 whole ix (offeredRow ([0,2],ff_)) (fun _ => true) = none := by
  unfold commit?; rw [issued_word]; decide +kernel

def remaining := erase st 1
def remainingWord : List (List Nat × Pattern) := [([1,1],tt_),([1,3],ff_),([3,2],ff_)]

private theorem remaining_active : eligible tables remaining 10 whole = true := by
  apply (eligible_iff ..).mpr
  obtain ⟨_,whole',e,f⟩ := (eligible_iff ..).mp active
  exact ⟨by decide,whole',e,f⟩

theorem surviving_copy : issueOne machine tables remaining 10 whole ix = remainingWord.map offeredRow := by
  have ref : readSchema? tables remaining ix = some schema :=
    (readSchema_iff tables remaining ix queries (by rfl) schema).mpr ⟨rfl,(liveRead_iff ..).mpr ⟨by decide,rfl⟩⟩
  have selectedRows : surviving fs remaining schema redex = remainingWord := by
    rw [remaining,surviving_erase,source_word]
    decide_cbv
  rw [issueOne,ite_eq_left remaining_active,selected,ref]
  change offered (m := machine) tables remaining ix 10 ctx redex schema = _
  unfold offered; rw [ite_eq_left (show isData redex = true by decide_cbv)]
  rw [show surviving tables.facts remaining schema redex = remainingWord from selectedRows]
  rfl

/-- The two receipts initially share both a value and a relation-row value.
After removal of physical fact 1, the [0,0] receipt is stale. The two
reads of physical fact 2 in the [1,1] receipt still commit to the same value. -/
theorem removed_and_surviving :
    let stale := offeredRow ([0,0],tt_)
    let other := offeredRow ([1,1],tt_)
    stale.result = other.result ∧
    commit? machine tables remaining 10 whole ix stale (fun _ => true) = none ∧
    commit? machine tables remaining 10 whole ix other (fun _ => true) = some (other.updated remaining) := by
  intro stale other
  obtain ⟨c,ok⟩ := compiler
  refine ⟨rfl,?_,?_⟩
  · apply stale_fact tables remaining 10 whole ix support ok data remaining_active _ _ (x := (1,edge tt_ tt_))
    · decide +kernel
    · exact Or.inl (by decide)
  · have one : other ∈ issueOne machine tables remaining 10 whole ix := surviving_copy ▸ List.mem_cons_self
    have u := (issued_iff machine tables remaining 10 whole ix support ok data remaining_active other).mp one
    exact (commit_iff tables remaining 10 whole ix support ok data remaining_active other _ _).mpr ⟨u,rfl,rfl⟩

theorem modified_selected_fact :
    let changed := {st with label := Function.update st.label 1 (factTree (edge ff_ ff_))}
    commit? machine tables changed 10 whole ix (offeredRow ([0,0],tt_)) (fun _ => true) = none := by
  intro changed; obtain ⟨c,ok⟩ := compiler
  have admit' : eligible tables changed 10 whole = true := by
    apply (eligible_iff ..).mpr
    obtain ⟨live,_,e,f⟩ := (eligible_iff ..).mp active
    exact ⟨live,rfl,e,f⟩
  apply stale_fact tables changed 10 whole ix support ok data admit' _ _ (x := (1,edge tt_ tt_))
  · decide +kernel
  · right
    change factTree (edge ff_ ff_) ≠ factTree (edge tt_ tt_)
    intro eq
    exact (by decide : Pattern.apply "fact" [.apply "Edge" [ff_,ff_]] ≠ .apply "fact" [.apply "Edge" [tt_,tt_]]) (EvaluationMetagraphValues.tree_injective eq)

/-- The actual indexed clause and the labelled physical rule both fire
for each of the seven observed witnesses; inconsistent shared variables
cannot be made acceptable by selecting two otherwise-live fact roots. -/
theorem generated_pair_of_firings (R : ComputedConditions.Relations) (origin : NamesOnTheStep.Expr) :
    ∃ program, IndexedQueryCompiler.compile left right queries = some program ∧
      (∀ r, Physical tables st 10 whole ix queries program R origin r (fun _ => true) [] ↔ r ∈ word.map offeredRow) ∧
      ¬ Physical tables st 10 whole ix queries program R origin (offeredRow ([0,2],ff_)) (fun _ => true) [] := by
  obtain ⟨program,ok⟩ := compiler
  have law (r : Receipt Nat) : Physical tables st 10 whole ix queries program R origin r (fun _ => true) [] ↔ r ∈ word.map offeredRow := by
    rw [←issued_word]
    exact (issued_iff_physical tables st 10 whole ix support ok data active R origin r _ rfl [] (fun _ mem => nomatch mem)).symm
  exact ⟨program,ok,law,fun bad => (by decide_cbv : offeredRow ([0,2],ff_) ∉ word.map offeredRow) ((law _).mp bad)⟩

theorem checked_entry : run? machine tables st 10 whole ix = some (word.map offeredRow) := by
  obtain ⟨program,ok⟩ := compiler
  have yes := (admit_iff rule fs.facts queries program).mpr ⟨support,data,ok⟩
  change (admit? rule fs.facts).bind _ = _
  rw [yes]; exact congrArg some issued_word

theorem builtin_declined :
    admit? {rule with premises := [.relationQuery "eq" [.fvar "x",.fvar "z"]]} fs.facts = none := by decide_cbv

theorem unbound_result_declined :
    admit? {rule with right := .fvar "unaccounted"} fs.facts = none := by decide_cbv

#print axioms checked_entry
#print axioms generated_pair_of_firings
#print axioms removed_and_surviving
#print axioms issued_word
#print axioms physical_word
end Mettapedia.GSLT.Compilation.EvaluationStoredQuery.Controls
