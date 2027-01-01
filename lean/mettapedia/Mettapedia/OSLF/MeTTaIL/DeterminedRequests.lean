module

public import Mettapedia.OSLF.MeTTaIL.RuleComparison
public import Mettapedia.OSLF.MeTTaIL.ArgumentSpines

/-!
# Premises with determined inputs and closed verdicts

A rule may ask for steps below binders and separately for every member
of a collection. The test follows the actual sequence of frames. It
requires each request variable to be bound when the call is made and
each reply to bind no variable. The reply may itself contain binders.
Such calls preserve the full evidence, including ordered repeated uses.
A rule introducing an unknown in the request must use schematic search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.DeterminedRequests

open Syntax Match Engine BindingSupply RuleComparison CaptureBindingSpec

def suppliedAt (f : Frame) (sites : Pattern) (d : Nat) (source : Pattern) : Bool :=
  if f.address.isSome then
    (spineOccurrences (fun _ => 0) .left [] d source).all fun o =>
      ArgumentSpines.active f sites o.occurrence.name o.occurrence.path o.depth
  else coincidentDepths sites f.sites

def ready (sites : Pattern) (f : Frame) (keys : List Slot) (p : Premise) : Bool :=
  match stepEndpoints p with
  | none => false
  | some (s,t) =>
    s.freeFvarNames.all (keys.map Prod.fst).contains && t.freeFvarNames.isEmpty &&
      Inputs.schematic.level f p == stepDepth sites p &&
      suppliedAt f sites (stepDepth sites p) s

def localKeys (keys : List Slot) (x : String) : List Slot :=
  (x,none) :: keys.filter (fun k => k.1 != x)

def test : Pattern → Test
  | _, f, _, .relationQuery n ps => QueryColumns.check f n ps
  | sites, f, keys, .forAll c x p =>
    test (bodySites sites c x) (Inputs.schematic.localSites f c x p) (localKeys keys x) p
  | sites, f, keys, p => ready sites f keys p
termination_by structural _ _ _ p => p

def supported (r : RewriteRule) := accepts (test (captureSites r)) r

variable {l : LanguageDef.Source} {env : RelationEnv} {p : Premise} {s t : Pattern}
  {sites : Pattern} {keys : List Slot} {f : Frame} {bs : Bindings} {d : Nat}

theorem send (bs : Bindings) (ok : suppliedAt f sites d s) :
    Inputs.schematic.send f bs d s = applyBindingsMoved? sites bs d s := by
  cases h : f.address with
  | none =>
    simp only [suppliedAt,h,Option.isSome_none,Bool.false_eq_true,ite_false] at ok
    simp only [Inputs.send,h]
    exact ((sameDepths ok).instantiate bs d s).symm
  | some _ =>
    simp only [suppliedAt,h,Option.isSome_some,ite_true] at ok
    simp only [Inputs.send,h]
    exact ArgumentSpines.instantiate bs [] d s (List.all_eq_true.mp ok)

theorem closed {t : Pattern} (fixed : t.freeFvarNames = []) (read : OccurrenceReading)
    (v : Pattern) (d : Nat) :
    matchPatternReading Frame.agrees read [] d t v = matchPattern t v ∧
    ∀ a ∈ matchPattern t v, a = [] := by
  have empty : ReadAlike read identityReading (spineOccurrences (fun _ => 0) .right [] d t) := by
    intro o m _
    have uses := DeclaredInstantiation.mem_freeFvarNames_of_mem_spineOccurrences
      (fun _ => 0) .right [] d t o m
    rw [fixed] at uses
    cases uses
  have linear := LinearReading.term Frame.agrees (· == ·) identityReading [] d t v
    (by rw [fixed]; exact List.nodup_nil)
  rw [matchPatternReading_congr _ _ _ _ _ _ _ empty,linear.agree,matchPatternReading_identity]
  refine ⟨rfl,?_⟩
  intro a m
  rw [← matchPatternReading_identity [] d] at m
  have perm := linear.keys a m
  rw [fixed] at perm
  exact List.map_eq_nil_iff.mp perm.eq_nil

theorem call (m : Inputs) (out : Bindings) (t' : Pattern)
    (shape : stepEndpoints p = some (s,t))
    (ok : ready sites f keys p) (held : Satisfies bs keys) :
    let loc := location m sites f
    let level := m.level loc p
    m.request? loc bs level s out = applyBindingsMoved? sites bs (stepDepth sites p) s ∧
    m.outputs loc level t t' (m.enter? bs s out) = matchPattern t t' ∧
    (∀ a ∈ matchPattern t t', a = []) ∧ m.resolve? bs s [] out = some bs := by
  simp only [ready,shape,Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at ok
  obtain ⟨⟨⟨uses,ground⟩,depth⟩,fields⟩ := ok
  have filled := held.present (p := s) fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp uses _ h)
  have inserted := Fixed.supplied filled out
  have noValue := (closed ground identityReading t' 0).2
  cases m with
  | literal => exact ⟨rfl,rfl,noValue,rfl⟩
  | schematic =>
    simp only [location,depth]
    refine ⟨?_,?_,noValue,?_⟩
    · rw [Inputs.request?,inserted]
      exact send bs fields
    · cases h : f.address <;> simp only [Inputs.outputs,inserted,h] <;> exact (closed ground _ _ _).1
    · rw [Inputs.resolve?,inserted]
      rfl

theorem step_ready (h : test sites f keys p) (ends : stepEndpoints p = some (s,t)) :
    ready sites f keys p ∧ after keys p = keys := by
  cases p <;> first | exact ⟨h,rfl⟩ | cases ends

variable {i j : Inputs} {result : Bindings} {w : Witness} {ws : List Witness}

theorem localSites (m : Inputs) (sites : Pattern) (f : Frame) (c x : String) (p : Premise) :
    m.localSites (location m sites f) c x p =
      location m (bodySites sites c x) (Inputs.schematic.localSites f c x p) := by
  cases m <;> rfl

mutual
theorem move (service : RootQueries.Echoes env) (rules : l.rewrites.all supported)
    (j : Inputs) {s t : Pattern} (w : Witness) (valid : i.StepValid env l s w t) :
    j.StepValid env l s w t := by
  cases valid with
  | @rule _ _ k r a b proofs found hit ps reduced =>
    have ok : accepts (test (captureSites r)) r := List.all_eq_true.mp rules r (List.mem_of_getElem? found)
    rw [matchAt ok] at hit
    rw [start] at ps
    obtain ⟨alt,held⟩ := moveList service rules j (matched hit) (Bool.and_eq_true_iff.mp ok).2 proofs ps
    exact .rule (witnesses := proofs) (initial := a) found (by rwa [matchAt ok]) (by rwa [start]) ((reduct ok i j held).symm.trans reduced)
termination_by structural w

theorem moveList (service : RootQueries.Echoes env) (rules : l.rewrites.all supported)
    (j : Inputs) {sites : Pattern} {keys : List Slot} {f : Frame} {bs : Bindings}
    {result : Bindings} {ps : List Premise} (held : Satisfies bs keys)
    (ok : check (test sites) f keys ps) (ws : List Witness)
    (valid : i.PremisesValid env l (location i sites f) bs ps ws result) :
    j.PremisesValid env l (location j sites f) bs ps ws result ∧ Satisfies result (ps.foldl after keys) := by
  cases valid with
  | nil => exact ⟨.nil _,held⟩
  | @cons _ _ mid _ p ps first rest child tail =>
    obtain ⟨one,more⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨answer,added⟩ := moveOne service rules j held one first child
    rw [next] at tail
    obtain ⟨others,done⟩ := moveList service rules j added more rest tail
    exact ⟨.cons answer (by rw [next]; exact others),done⟩
termination_by structural ws

theorem moveOne (service : RootQueries.Echoes env) (rules : l.rewrites.all supported)
    (j : Inputs) {sites : Pattern} {keys : List Slot} {f : Frame} {bs : Bindings}
    {result : Bindings} {p : Premise} (held : Satisfies bs keys) (ok : test sites f keys p) (w : Witness)
    (valid : i.PremiseValid env l (location i sites f) bs p w result) :
    j.PremiseValid env l (location j sites f) bs p w result ∧ Satisfies result (after keys p) := by
  cases valid with
  | base kind member =>
    cases p with
    | relationQuery n args => exact queryTransfer ok (.inr service) held (.base kind member)
    | freshness => cases ok
    | _ => cases kind
  | @step _ _ matched _ _ _ _ _ v sub ends ask child got merged =>
    have ⟨checked,same⟩ := step_ready ok ends
    obtain ⟨fromHere,reply,empty,bind⟩ := call i result v ends checked held
    rw [reply] at got
    cases empty _ got
    rw [bind] at merged
    cases merged
    obtain ⟨toThere,answer,_,done⟩ := call j bs v ends checked held
    exact ⟨.step ends (toThere.trans (fromHere.symm.trans ask)) (move service rules j sub child)
      (by rwa [answer]) done,by rwa [same]⟩
  | @forAll _ _ c x body _ _ bodies values each =>
    rw [localSites] at each
    refine ⟨.forAll values ?_,held⟩
    rw [localSites]
    exact moveEach service rules j held ok bodies each
termination_by structural w

theorem moveEach (service : RootQueries.Echoes env) (rules : l.rewrites.all supported)
    (j : Inputs) {sites : Pattern} {keys : List Slot} {f : Frame} {bs : Bindings}
    {p : Premise} {x : String} {elements : List Pattern} (held : Satisfies bs keys)
    (ok : test sites f (localKeys keys x) p) (ws : List Witness)
    (valid : i.ForAllValid env l (location i sites f) bs x p elements ws) :
    j.ForAllValid env l (location j sites f) bs x p elements ws := by
  cases valid with
  | nil => exact .nil
  | @cons _ _ _ _ _ _ _ head tail first rest =>
    exact .cons (moveOne service rules j held.member ok head first).1 (moveEach service rules j held ok tail rest)
termination_by structural ws
end

theorem witness_iff (service : RootQueries.Echoes env) (rules : l.rewrites.all supported) :
    Fixed.StepValid env l s w t ↔ StepValid env l s w t :=
  ⟨move service rules .schematic w,move service rules .literal w⟩

#print axioms witness_iff


end Mettapedia.OSLF.MeTTaIL.ReferenceStep.DeterminedRequests
