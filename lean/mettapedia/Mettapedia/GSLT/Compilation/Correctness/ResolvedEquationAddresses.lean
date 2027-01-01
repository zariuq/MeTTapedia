module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections
public import Mettapedia.OSLF.MeTTaIL.RuleBindingSiteDepth
public import Mettapedia.Data.List.OptionMapM

/-! # The two readings of a placed equation

The authored order of premises, endpoints and substitution arguments
determines each collection choice. The names of the chosen operations
can add child edges to occurrence addresses. The readback below recovers
the original addresses, including remainders and occurrences in nested
premises, with the selected arguments still in their original order.
Exchanging endpoints commutes with this readback.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CaptureBindingSpec
open Mettapedia.GSLT.LanguageDef.ModuleSource
open EtaOccurrenceAddresses (address_of_entry moveFrom? entries stream streams)
open CarrierChoices (Labels fits)
open ResolvedCollections (body expressions move Placement)
open CollectionViews (Choice Read)
open ScopedEquationExecution (Orientation orientedRule exchangeSite exchangeOccurrence exchangeBindings)

private abbrev Fits (d : Labels) (p q : Pattern) := fits d p q = true

private theorem index {α β : Type} {R : α → β → Prop} {xs ys} (h : List.Forall₂ R xs ys) (i : Nat) :
    Option.Rel R xs[i]? ys[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons h _ ih => cases i with
    | zero => exact .some h
    | succ i => exact ih i

private theorem split {α : Type} {R : α → α → Prop} {d : Labels} {as bs : List α}
    (f : α → List Pattern) (sizes : ∀ a b, R a b → (f a).length = (f b).length)
    (pairs : List.Forall₂ R as bs) {xs ys : List Pattern}
    (all : List.Forall₂ (Fits d) (as.flatMap f ++ xs) (bs.flatMap f ++ ys)) :
    List.Forall₂ (fun a b => R a b ∧ List.Forall₂ (Fits d) (f a) (f b)) as bs ∧
      List.Forall₂ (Fits d) xs ys := by
  induction pairs with
  | nil => exact ⟨.nil,all⟩
  | @cons a b tail rest h _ ih =>
    simp only [List.flatMap_cons,List.append_assoc] at all
    have length := sizes a b h
    have first : List.Forall₂ (Fits d) (f a) (f b) := by
      have kept := List.forall₂_take (f a).length all
      rwa [List.take_left,length,List.take_left] at kept
    have more : List.Forall₂ (Fits d) (tail.flatMap f ++ xs) (rest.flatMap f ++ ys) := by
      have rest := List.forall₂_drop (f a).length all
      rwa [List.drop_left,length,List.drop_left] at rest
    obtain ⟨later,last⟩ := ih more
    exact ⟨.cons ⟨h,first⟩ later,last⟩

private inductive SamePremise : Premise → Premise → Prop
  | freshness {x s t} : SamePremise (.freshness ⟨x,s⟩) (.freshness ⟨x,t⟩)
  | congruence {s t u v} : SamePremise (.congruence s t) (.congruence u v)
  | scopedStep {bs k s t u v} :
      SamePremise (.scopedStep ⟨bs,k,s,t⟩) (.scopedStep ⟨bs,k,u,v⟩)
  | query {rel xs ys} : List.length xs = List.length ys →
      SamePremise (.relationQuery rel xs) (.relationQuery rel ys)
  | each {c x p q} : SamePremise p q → SamePremise (.forAll c x p) (.forAll c x q)

private theorem SamePremise.size (p q : Premise) (h : SamePremise p q) :
    (LanguageDef.Source.premisePatterns p).length = (LanguageDef.Source.premisePatterns q).length := by
  induction h <;> first | rfl | assumption

private abbrev Paired (d : Labels) (p q : Premise) :=
  SamePremise p q ∧ List.Forall₂ (Fits d) (LanguageDef.Source.premisePatterns p) (LanguageDef.Source.premisePatterns q)

private theorem underneath {d p q} (h : Paired d p q) (count : Nat) :
    Option.Rel (Paired d) (quantifiedBody? count p) (quantifiedBody? count q) := by
  induction count generalizing p q with
  | zero => exact .some h
  | succ n ih =>
    obtain ⟨same,ports⟩ := h
    cases same <;> first | exact .none | exact ih ⟨by assumption,ports⟩

private theorem at_premise {d : Labels} {r t : RewriteRule}
    (ps : List.Forall₂ (Paired d) r.premises t.premises) (i n k : Nat) :
    Option.Rel (Fits d) (sitePattern? r (.premise i n k)) (sitePattern? t (.premise i n k)) ∧
      siteBinderDepth? r (.premise i n k) = siteBinderDepth? t (.premise i n k) := by
  simp only [sitePattern?,siteBinderDepth?]
  have selected := index ps i
  generalize r.premises[i]? = a, t.premises[i]? = b at selected ⊢
  cases selected with
  | none => exact ⟨.none,rfl⟩
  | some h =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    rename_i p q
    have inner := underneath h n
    generalize quantifiedBody? n p = old, quantifiedBody? n q = new at inner ⊢
    cases inner with
    | none => exact ⟨.none,rfl⟩
    | some ok =>
      obtain ⟨frame,terms⟩ := ok
      cases frame with
      | freshness =>
        obtain ⟨one,_⟩ := List.forall₂_cons.mp terms
        split <;> first | exact ⟨.some one,rfl⟩ | exact ⟨.none,rfl⟩
      | congruence | scopedStep =>
        obtain ⟨one,rest⟩ := List.forall₂_cons.mp terms
        have two := (List.forall₂_cons.mp rest).1
        refine ⟨?_,rfl⟩
        simp only [Option.bind_some]
        split
        · exact .some one
        · split <;> first | exact .some two | exact .none
      | query size => exact ⟨index terms k,by simp [size]⟩
      | each => exact ⟨.none,rfl⟩

section Traverse

variable {l : LanguageDef.Source} {α β : Type}

private theorem next {act : Read l α} {cont : α → Read l β} {before after : List (Choice l)} {out : β}
    (ok : (act >>= cont).run before = .ok (out,after)) :
    ∃ a mid, act.run before = .ok (a,mid) ∧ (cont a).run mid = .ok (out,after) := by
  rw [StateT.run_bind] at ok
  cases h : act.run before with
  | error msg => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨a,mid⟩ := pair
    rw [h] at ok
    exact ⟨a,mid,rfl,ok⟩

private def Reads (f : α → Read l β) (a : α) (b : β) :=
  ∃ cs ds, (f a).run cs = .ok (b,ds)

private theorem list_read {f : α → Read l β} {cs ds} {xs : List α} {ys : List β}
    (ok : (xs.mapM f).run cs = .ok (ys,ds)) : List.Forall₂ (Reads f) xs ys := by
  induction xs generalizing cs ys with
  | nil => rw [List.mapM_nil] at ok; cases ok; exact .nil
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,mid,first,later⟩ := next ok
    obtain ⟨zs,_,rest,last⟩ := next later
    cases last
    exact .cons ⟨_,_,first⟩ (ih rest)

private theorem premise_read {w : CollectionViews.Walk (Read l)} (p q : Premise)
    (ok : Reads (CollectionViews.premise w) p q) : SamePremise p q := by
  induction p generalizing q with
  | freshness c =>
    obtain ⟨_,_,h⟩ := ok
    rw [CollectionViews.premise] at h
    obtain ⟨_,_,_,last⟩ := next h
    cases last
    exact .freshness
  | congruence s t | scopedStep _ =>
    obtain ⟨_,_,h⟩ := ok
    rw [CollectionViews.premise] at h
    obtain ⟨_,_,_,later⟩ := next h
    obtain ⟨_,_,_,last⟩ := next later
    cases last
    constructor
  | relationQuery rel args =>
    obtain ⟨_,_,h⟩ := ok
    rw [CollectionViews.premise] at h
    obtain ⟨_,_,read,last⟩ := next h
    cases last
    exact .query (list_read read).length_eq
  | forAll c x p ih =>
    obtain ⟨_,_,h⟩ := ok
    rw [CollectionViews.premise] at h
    obtain ⟨_,_,read,last⟩ := next h
    cases last
    exact .each (ih _ ⟨_,_,read⟩)

private def Annotated (x y : MetavariableOccurrence) :=
  ∃ args, y = {x with arguments := args} ∧ x.arguments.length = args.length

private theorem shape {r : RewriteRule} {out} {ops : List GrammarRule} {cs : List (Choice l)}
    (ok : CollectionViews.resolve (l := l) ops (body r) cs = .ok out) :
    List.Forall₂ SamePremise r.premises out.1.premises ∧ List.Forall₂ Annotated (body r).2 out.2 := by
  unfold CollectionViews.resolve at ok
  cases h : (CollectionViews.rule (CollectionViews.read l ops) (body r)).run cs with
  | error msg => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨built,remaining⟩ := pair
    simp only [h,bind,Except.bind] at ok
    split at ok
    · cases ok
      unfold CollectionViews.rule at h
      obtain ⟨_,_,ps,second⟩ := next h
      obtain ⟨_,_,_,third⟩ := next second
      obtain ⟨_,_,_,fourth⟩ := next third
      obtain ⟨_,_,fields,end_⟩ := next fourth
      cases end_
      refine ⟨(list_read ps).imp premise_read,(list_read fields).imp ?_⟩
      rintro x y ⟨_,_,here⟩
      obtain ⟨args,_,read,result⟩ := next here
      cases result
      exact ⟨_,rfl,(list_read read).length_eq⟩
    · contradiction

end Traverse

private def Shift (r t : RewriteRule) (o v : MetavariableOccurrence) :=
  ∃ args, o.arguments.length = List.length args ∧ move r t {o with arguments := args} = some v

private theorem combine {r t a b c} (ann : List.Forall₂ Annotated a b)
    (placed : List.Forall₂ (fun x y => move r t x = some y) b c) :
    List.Forall₂ (Shift r t) a c := by
  induction ann generalizing c with
  | nil => cases placed; exact .nil
  | cons h _ ih =>
    cases placed with
    | cons step rest =>
      obtain ⟨args,rfl,arity⟩ := h
      exact .cons ⟨args,arity,step⟩ (ih rest)

private theorem shifts {r t : RewriteRule} {out} (chosen : List.Forall₂ Annotated (body r).2 out.2)
    (placed : ResolvedCollections.place r out = .ok t) :
    t.premises = out.1.premises ∧ List.Forall₂ (Shift r t) (body r).2 (body t).2 := by
  let row := {r with premises := out.1.premises, left := out.1.left, right := out.1.right}
  unfold ResolvedCollections.place at placed
  cases bound : r.bindings with
  | none =>
    simp only [bound] at placed
    cases placed
    exact ⟨rfl,by simp [body,bound]⟩
  | some spec =>
    simp only [bound] at placed
    let base := {row with bindings := some spec}
    cases h : out.2.mapM (move r base) with
    | none => rw [h] at placed; contradiction
    | some uses =>
      rw [h] at placed
      cases placed
      let result := {row with bindings := some {spec with occurrences := uses}}
      have same : move r base = move r result := by
        funext o
        unfold move
        cases o.site <;> rfl
      rw [same] at h
      exact ⟨rfl,combine chosen (Mettapedia.Data.List.option_mapM_forall₂ _ _ _ h)⟩

/-- The selected positions are valid on both sides. A path can be
traversed in either direction with any supplied substitution, without
altering the substitution or the enclosing binder depth. -/
structure Address (r t : RewriteRule) (o v : MetavariableOccurrence) : Prop where
  name : v.name = o.name
  site : v.site = o.site
  arity : o.arguments.length = v.arguments.length
  before : occurrenceDeclared r o
  after : occurrenceDeclared t v
  depth : occurrenceDepthAtSite? t v.site v.path = occurrenceDepthAtSite? r o.site o.path
  forward : ∀ args, move r t {o with arguments := args} = some {v with arguments := args}
  backward : ∀ args, move t r {v with arguments := args} = some {o with arguments := args}

abbrev Linked (d : Labels) (r t : RewriteRule) (o v : MetavariableOccurrence) :=
  Address r t o v ∧ List.Forall₂ (fun x y => fits d x y) o.arguments v.arguments

private theorem found {d p q o v} (fit : Fits d p q) (ok : CarrierChoices.relocate p q o = some v) :
    occurrenceAt? p o.path = some o.name ∧
    ∀ args, CarrierChoices.relocate p q {o with arguments := args} = some {v with arguments := args} := by
  unfold CarrierChoices.relocate moveFrom? at ok ⊢
  cases lookup : (CarrierChoices.pairs o.site p q).find? (fun z => z.1.occurrence.path == o.path) with
  | none => rw [lookup] at ok; contradiction
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have mem := List.mem_of_find?_eq_some lookup
    have address : a.occurrence.path = o.path := by simpa using List.find?_some lookup
    have source := (address_of_entry (List.of_mem_zip mem).1).2.1
    have same := List.forall₂_zip (CarrierChoices.positions o.site fit [] [] 0) mem
    rw [lookup] at ok
    simp only [Option.bind_eq_bind,Option.bind_some] at ok
    split at ok
    · rename_i h
      have shift : Substitution.liftBVars 0 0 = id := funext fun p => Substitution.liftBVars_zero p 0
      simp only [same.2.1,Nat.sub_self,shift,List.map_id] at ok
      cases ok
      constructor
      · rwa [←address,eq_of_beq h]
      · intro args
        simp [lookup,eq_of_beq h,same.2.1,shift]
    · contradiction

private theorem address {d : Labels} {r t : RewriteRule} {o v : MetavariableOccurrence}
    (sites : ∀ s, Option.Rel (Fits d) (sitePattern? r s) (sitePattern? t s) ∧
      siteBinderDepth? r s = siteBinderDepth? t s) (placed : Shift r t o v) : Address r t o v := by
  obtain ⟨args,size,path⟩ := placed
  have detail := path
  simp only [move,Option.bind_eq_bind,Option.bind_eq_some_iff] at detail
  obtain ⟨p,original,q,selected,moved⟩ := detail
  obtain ⟨patterns,base⟩ := sites o.site
  rw [original,selected] at patterns
  cases patterns with
  | some fit =>
    obtain ⟨read,other⟩ := found fit moved
    have readAt : occurrenceAt? p o.path = some o.name := read
    have forward (actual : List Pattern) :
        move r t {o with arguments := actual} = some {v with arguments := actual} := by
      simp only [move,original,selected,Option.bind_eq_bind,Option.bind_some]
      exact other actual
    have backward (actual : List Pattern) :
        move t r {v with arguments := actual} = some {o with arguments := actual} := by
      obtain ⟨_,go,back,_⟩ := ResolvedCollections.move_reversible
        (o := {o with arguments := actual}) fit original selected readAt
      rw [Option.some.inj (go.symm.trans (forward actual))] at back
      exact back
    obtain ⟨at_,go,_,seen,depth⟩ := ResolvedCollections.move_reversible
      (o := {o with arguments := args}) fit original selected readAt
    obtain rfl := Option.some.inj (path.symm.trans go)
    refine ⟨rfl,rfl,size,?_,?_,?_,forward,backward⟩
    · simp [occurrenceDeclared,original,readAt]
    · simp [occurrenceDeclared,selected,seen]
    · simp only [occurrenceDepthAtSite?,original,selected,base,Option.bind_eq_bind,Option.bind_some]
      cases siteBinderDepth? t o.site with
      | none => rfl
      | some n =>
        have same : occurrenceDepthAt? q at_ 0 = occurrenceDepthAt? p o.path 0 := depth
        simpa only [Nat.zero_add,Option.bind_some] using (occurrenceDepthAt?_add q at_ 0 n).trans
          ((congrArg (Option.map (· + n)) same).trans (occurrenceDepthAt?_add p o.path 0 n).symm)

/-- The selected arguments project to the same operands in the original
notation. The explicit heads were checked recursively by `fits`. -/
theorem operands {d r t o v} (h : Linked d r t o v) :
    o.arguments.map (CoreReduction.unwrap d) = v.arguments.map (CoreReduction.unwrap d) := by
  simpa only [CoreReduction.unwrapList_eq_map] using
    CarrierChoices.erased_list d ((CarrierChoices.aligned_iff _ _ _).mpr h.2)

/-- Placement preserves every explicitly declared occurrence, in order,
including uses in a quantified body and in a collection remainder. -/
theorem addresses {notationLanguage signature r t cs}
    (valid : Placement notationLanguage signature r t cs) :
    List.Forall₂ (Linked (CoreReduction.bareLabels notationLanguage) r t) (body r).2 (body t).2 := by
  obtain ⟨out,chosen,placed⟩ := valid.selected
  obtain ⟨premises,ann⟩ := shape chosen
  obtain ⟨ps,placed⟩ := shifts ann placed
  rw [←ps] at premises
  let d := CoreReduction.bareLabels notationLanguage
  have all := valid.operands
  simp only [expressions,List.append_assoc,List.cons_append,List.nil_append] at all
  obtain ⟨guards,rest⟩ := split LanguageDef.Source.premisePatterns SamePremise.size premises all
  obtain ⟨left,ends⟩ := List.forall₂_cons.mp rest
  obtain ⟨right,args⟩ := List.forall₂_cons.mp ends
  have sites (s : RulePatternSite) : Option.Rel (Fits d) (sitePattern? r s) (sitePattern? t s) ∧
      siteBinderDepth? r s = siteBinderDepth? t s := by
    cases s with
    | left => exact ⟨.some left,rfl⟩
    | right => exact ⟨.some right,rfl⟩
    | premise i n k => exact at_premise guards i n k
  have moved := placed.imp (fun _ _ h => address sites h)
  exact (split MetavariableOccurrence.arguments (fun _ _ h => h.arity) moved
    (xs := []) (ys := []) (by simpa only [List.append_nil] using args)).1

private def turn (e : SpineOccurrence) := {e with occurrence := exchangeOccurrence e.occurrence}

mutual
private theorem turned (site : RulePatternSite) (path : List Nat) (k : Nat) (p : Pattern) :
    stream (exchangeSite site) path k p = (stream site path k p).map turn := by
  cases p with
  | fvar | bvar => rfl
  | apply _ xs => exact turned_list site path k 0 xs
  | lambda _ t => exact turned site _ _ t
  | multiLambda _ _ t => exact turned site _ _ t
  | subst a b =>
    rw [stream,stream,spineOccurrences,spineOccurrences,List.map_append]
    exact congrArg₂ List.append (turned site _ _ a) (turned site _ _ b)
  | collection _ xs rest =>
    rw [stream,stream,spineOccurrences,spineOccurrences,List.map_append]
    exact congrArg₂ List.append (turned_list site path k 0 xs) (by cases rest <;> rfl)
termination_by structural p

private theorem turned_list (site : RulePatternSite) (path : List Nat) (k i : Nat) (xs : List Pattern) :
    streams (exchangeSite site) path k i xs = (streams site path k i xs).map turn := by
  cases xs with
  | nil => rfl
  | cons p xs =>
    rw [streams,streams,spineOccurrencesList,spineOccurrencesList,List.map_append]
    exact congrArg₂ List.append (turned site _ _ p) (turned_list site path k (i+1) xs)
termination_by structural xs
end

private theorem reverse_relocate (p q : Pattern) (o : MetavariableOccurrence) :
    CarrierChoices.relocate p q (exchangeOccurrence o) =
      (CarrierChoices.relocate p q o).map exchangeOccurrence := by
  have paired : CarrierChoices.pairs (exchangeSite o.site) p q =
      (CarrierChoices.pairs o.site p q).map (Prod.map turn turn) := by
    change (stream (exchangeSite o.site) [] 0 p).zip (stream (exchangeSite o.site) [] 0 q) = _
    rw [turned,turned,List.zip_map]
    rfl
  have key : (fun z : SpineOccurrence × SpineOccurrence => z.1.occurrence.path ==
      (exchangeOccurrence o).path) ∘ Prod.map turn turn = (fun z => z.1.occurrence.path == o.path) := rfl
  rw [CarrierChoices.relocate,CarrierChoices.relocate,moveFrom?,moveFrom?,
    show (exchangeOccurrence o).site = exchangeSite o.site from rfl,paired,List.find?_map,key]
  cases (CarrierChoices.pairs o.site p q).find? (fun z => z.1.occurrence.path == o.path) with
  | none => rfl
  | some ab =>
    obtain ⟨a,b⟩ := ab
    simp only [Option.map_some,Prod.map,Option.bind_eq_bind,Option.bind_some,turn,exchangeOccurrence]
    by_cases h : o.name == a.occurrence.name <;> simp only [h,↓reduceIte] <;> rfl

private theorem reverse_pattern (q : Equation) (s : RulePatternSite) :
    sitePattern? (orientedRule q .reverse) (exchangeSite s) = sitePattern? (orientedRule q .forward) s := by
  cases s <;> rfl

/-- Resolving addresses and exchanging the two matchers commute.
Premise sites keep their quantifier depths and their field numbers. -/
theorem reverse_move (q t : Equation) (o : MetavariableOccurrence) :
    move (orientedRule q .reverse) (orientedRule t .reverse) (exchangeOccurrence o) =
      (move (orientedRule q .forward) (orientedRule t .forward) o).map exchangeOccurrence := by
  simp only [move,show (exchangeOccurrence o).site = exchangeSite o.site from rfl,reverse_pattern]
  cases sitePattern? (orientedRule q .forward) o.site <;>
    cases sitePattern? (orientedRule t .forward) o.site <;> first | rfl | exact reverse_relocate ..

private theorem reversed {q t : Equation} {d o v}
    (link : Linked d (orientedRule q .forward) (orientedRule t .forward) o v) :
    Linked d (orientedRule q .reverse) (orientedRule t .reverse)
      (exchangeOccurrence o) (exchangeOccurrence v) := by
  obtain ⟨h,fields⟩ := link
  refine ⟨⟨h.name,congrArg exchangeSite h.site,h.arity,?_,?_,?_,?_,?_⟩,fields⟩
  · rw [ScopedEquationExecution.occurrenceDeclared_exchanged]
    exact h.before
  · rw [ScopedEquationExecution.occurrenceDeclared_exchanged]
    exact h.after
  · exact (ScopedEquationExecution.occurrenceDepthAtSite?_exchanged t v.site v.path).trans
      (h.depth.trans (ScopedEquationExecution.occurrenceDepthAtSite?_exchanged q o.site o.path).symm)
  · intro args
    exact (reverse_move q t {o with arguments := args}).trans
      (congrArg (Option.map exchangeOccurrence) (h.forward args))
  · intro args
    exact (reverse_move t q {v with arguments := args}).trans
      (congrArg (Option.map exchangeOccurrence) (h.backward args))

theorem exchanged_occurrences (q : Equation) :
    (body (orientedRule q .reverse)).2 = (body (orientedRule q .forward)).2.map exchangeOccurrence := by
  cases h : q.bindings <;> simp [body,orientedRule,h,exchangeBindings]

theorem oriented_addresses {notationLanguage signature : LanguageDef.Source} {q t : Equation} {cs}
    (valid : Placement notationLanguage signature (orientedRule q .forward) (orientedRule t .forward) cs)
    (side : Orientation) :
    List.Forall₂ (Linked (CoreReduction.bareLabels notationLanguage)
      (orientedRule q side) (orientedRule t side))
        (body (orientedRule q side)).2 (body (orientedRule t side)).2 := by
  cases side with
  | forward => exact addresses valid
  | reverse =>
    rw [exchanged_occurrences,exchanged_occurrences]
    exact List.rel_map (fun _ _ h => reversed h) (addresses valid)

#print axioms addresses
#print axioms oriented_addresses
#print axioms reverse_move

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations
