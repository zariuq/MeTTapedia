module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleFirings
public import Mettapedia.GSLT.Compilation.Correctness.ResultTemplates

/-!
# Replay of typed firings from a source module

A witness describes the rule tree. Its preorder fixes where each
child's list of formation choices starts and ends. Replay checks that
list against the emitted instructions. A collection premise uses the
same incoming assignment independently for each member.

The right side receives the final local typing evidence. An instruction
that constructs its own result derivation issues no further typing query.
Only an outstanding obligation invokes the supplied formation procedure.

The only increasing bound is the one used by the typing procedure for
implicit substitution domains. A successful replay is conclusive at
every level. Every typed firing passes at all sufficiently high levels.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

open Mettapedia.OSLF.MeTTaIL Syntax Match
open OpenTypingSearch (Test)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration

variable {judge : Typing} (inspect : ∀ Δ p a, Test (judge Δ p a))

/-- Try values already supplied in the call, including individual
members of a quantified collection. Every proposal is checked in the
missing parameter's scope. The enumeration remains exhaustive. -/
def inhabitantTest (Γ : List TypeExpr) (bs : Bindings) (a : TypeExpr) :
    Test (∃ t, judge Γ t a) :=
  let values := bs.flatMap fun (_,p) => match p with
    | .collection _ xs _ => p :: xs
    | _ => [p]
  let check := fun p => inspect Γ p a
  ((Test.among values (R := fun t => judge Γ t a) check).either
    (Test.guess (R := fun t => judge Γ t a) check)).via (by
      constructor
      · rintro (⟨t,_,h⟩ | h)
        · exact ⟨t,h⟩
        · exact h
      · exact Or.inr)

/-- Enumerate only slots left open at the end of the call. -/
def residualTest (Γ : List TypeExpr) (bs : Bindings) (ctx : Context) :
    Test (Residual judge Γ ctx bs) :=
  match ctx with
  | [] => Test.known (by simp [Residual])
  | (x,Δ,a) :: rest => by
    cases found : bs.lookup x with
    | some t =>
      exact (residualTest Γ bs rest).via (by
        constructor
        · intro h y Ω b here
          rcases List.mem_cons.mp here with eq | later
          · cases eq; simp [found]
          · exact h _ _ _ later
        · exact fun h _ _ _ m => h _ _ _ (List.mem_cons_of_mem _ m))
    | none =>
      exact ((inhabitantTest inspect (Δ ++ Γ) bs a).both
          (residualTest Γ bs rest)).via (by
        constructor
        · intro h y Ω b here
          rcases List.mem_cons.mp here with eq | later
          · cases eq; exact fun _ => h.1
          · exact h.2 _ _ _ later
        · exact fun h => ⟨h x Δ a (by simp) found,fun _ _ _ m => h _ _ _ (List.mem_cons_of_mem _ m)⟩)

end Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleReplay

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Engine ReferenceStep
open ScopedPremiseCorrespondence (Inspection)
open ScopedPremiseCorrespondence.ToTransform (Test)
open TypedOccurrences (Formation Sites Demand compatible nested)
open TypedFirings
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open OpenTypingSearch.Test (exactTest known impossible)

abbrev Check := OpenTypingSearch.Test

/-- Only an ordinary premise can extend the surrounding assignment.
The checker still has to verify each proposed extension. -/
def returned (incoming : Bindings) : Witness → Bindings
  | .base result | .premiseStep _ _ _ result => result
  | .forAll _ | .rule .. => incoming

def finish (incoming : Bindings) : List Witness → Bindings
  | [] => incoming
  | w :: ws => finish (returned incoming w) ws

mutual
def count : Witness → Nat
  | .rule _ _ ws => (counts ws).succ
  | .premiseStep w _ _ _ => count w
  | .base _ => 0
  | .forAll ws => counts ws

def counts : List Witness → Nat
  | [] => 0
  | w :: ws => count w + counts ws
end

variable {n : Nat} {P : Program n} {typed : Typing}

mutual
theorem visits_length {Γ a b s w t ids} (h : Fires P typed Γ a b s w t ids) :
    ids.length = count w :=
  match h with
  | .rule _ _ _ _ children _ _ => by simp [count,(sequence_data children).1]
termination_by structural h

theorem port_data {Γ Ω before p d w after ids}
    (h : Performs P typed Γ Ω before p d w after ids) :
    ids.length = count w ∧ after = returned before w :=
  match h with
  | .fresh .. | .relation .. => ⟨rfl,rfl⟩
  | .call _ _ child _ _ => ⟨by rw [count]; exact visits_length child,rfl⟩
  | .each _ _ children => ⟨by rw [count]; exact traversal_length children,rfl⟩
termination_by structural h

theorem traversal_length {Γ Ω Λ before x a p d xs ws ids}
    (h : Traverse P typed Γ Ω Λ before x a p d xs ws ids) : ids.length = counts ws :=
  match h with
  | .nil => rfl
  | .cons _ head tail => by
    rw [List.length_append, (port_data head).1, traversal_length tail, counts]
termination_by structural h

theorem sequence_data {Γ locals before ps ds ws after ids}
    (h : Sequence P typed Γ locals before ps ds ws after ids) :
    ids.length = counts ws ∧ after = finish before ws :=
  match h with
  | .nil _ => ⟨rfl,rfl⟩
  | .cons head _ tail => by
    have u := port_data head
    have v := sequence_data tail
    exact ⟨by rw [List.length_append,u.1,v.1,counts],by rw [v.2,u.2,finish]⟩
termination_by structural h
end

/-- A fixed split records the two ordered lists, including repeated
uses of one and the same declaration. -/
theorem pieces {α : Type} (l r : List α) (m : Nat) (len : l.length = m) :
    (l ++ r).take m = l ∧ (l ++ r).drop m = r := by
  subst m
  exact ⟨List.take_left, List.drop_left⟩

theorem sequence_iff {Γ locals before p ps d ds w ws ids} :
    Sequence P typed Γ locals before (p :: ps) (d :: ds) (w :: ws)
      (finish before (w :: ws)) ids ↔
    Performs P typed Γ [] before p d w (returned before w) (List.take (count w) ids) ∧
    available typed Γ locals (returned before w) ∧
    Sequence P typed Γ locals (returned before w) ps ds ws
      (finish (returned before w) ws) (List.drop (count w) ids) := by
  constructor
  · intro step
    generalize finish before (w :: ws) = last at step
    cases step with
    | cons head ok tail =>
      rename_i mid first rest
      obtain ⟨len,rfl⟩ := port_data head
      obtain ⟨_,rfl⟩ := sequence_data tail
      obtain ⟨l,r⟩ := pieces _ rest _ len
      rw [l,r]
      exact ⟨head,ok,tail⟩
  · rintro ⟨head,ok,tail⟩
    simpa only [List.take_append_drop,finish] using Sequence.cons head ok tail

theorem traversal_iff {Γ Ω Λ before x a p d el els w ws ids} :
    Traverse P typed Γ Ω Λ before x a p d (el :: els) (w :: ws) ids ↔
    typed (Λ ++ Γ) el a ∧
    Performs P typed Γ Ω (bindParameter before x el) p d w
      (returned (bindParameter before x el) w) (List.take (count w) ids) ∧
    Traverse P typed Γ Ω Λ before x a p d els ws (List.drop (count w) ids) := by
  constructor
  · intro step
    cases step with
    | cons e head tail =>
      rename_i result first rest
      obtain ⟨len,rfl⟩ := port_data head
      obtain ⟨l,r⟩ := pieces _ rest _ len
      rw [l,r]
      exact ⟨e,head,tail⟩
  · rintro ⟨e,head,tail⟩
    simpa only [List.take_append_drop] using Traverse.cons e head tail

theorem rule_iff {Γ a b s index initial ws t} {i : P.Site} {ids : List P.Site} :
    Fires P typed Γ a b s (.rule index initial ws) t (i :: ids) ↔
    (index = (P.index i).val ∧ a = (P.formation i).input ∧ b = (P.formation i).output) ∧
    typed Γ s (P.formation i).input ∧ initial ∈ ScopedPatterns.run (P.code i).left s ∧
    available typed Γ (P.formation i).locals initial ∧
    Sequence P typed Γ (P.formation i).locals initial (P.code i).tests
      (P.formation i).premises ws (finish initial ws) ids ∧
    ScopedPatterns.emit (P.code i).right (finish initial ws) = some t ∧
    typed Γ t (P.formation i).output := by
  constructor
  · intro step
    cases step with
    | rule _ source matched ready ps out target =>
      obtain ⟨_,rfl⟩ := sequence_data ps
      exact ⟨⟨rfl,rfl,rfl⟩,source,matched,ready,ps,out,target⟩
  · rintro ⟨⟨rfl,rfl,rfl⟩,source,matched,ready,ps,out,target⟩
    exact .rule i source matched ready ps out target

variable (judge : ∀ Γ p a, Check (typed Γ p a))

def bindings (Γ : List TypeExpr) (bs : Bindings) (locals : TypedOccurrences.Context) :
    Check (available typed Γ locals bs) :=
  match locals with
  | [] => known (by simp [available])
  | (x,Δ,t) :: rest => by
    cases e : bs.lookup x with
    | none => exact (bindings Γ bs rest).via (by
        constructor
        · intro h y slots a mem
          rcases List.mem_cons.mp mem with eq | m
          · cases eq; simp [e]
          · exact h _ _ _ m
        · exact fun h _ _ _ m => h _ _ _ (List.mem_cons_of_mem _ m))
    | some p =>
      exact ((judge (Δ ++ Γ) p t).both (bindings Γ bs rest)).via (by
        constructor
        · intro h y slots a mem
          rcases List.mem_cons.mp mem with eq | m
          · cases eq; simpa [e] using h.1
          · exact h.2 _ _ _ m
        · intro h
          exact ⟨h _ _ _ (by simp) _ e,fun _ _ _ m => h _ _ _ (List.mem_cons_of_mem _ m)⟩)

def columns (Γ : List TypeExpr) (xs : List Pattern) (ts : List TypeExpr) :
    Check (List.Forall₂ (typed Γ) xs ts) :=
  match xs,ts with
  | [],[] => known .nil
  | _::_,[] | [],_::_ => impossible (by intro h; cases h)
  | x :: tail,t :: rest =>
    ((judge Γ x t).both (columns Γ tail rest)).via
      ⟨fun h => .cons h.1 h.2,by intro h; cases h; exact ⟨by assumption,by assumption⟩⟩


def scope (active : List TypeExpr) (depth : Nat) (declaration : Option (List TypeExpr × TypeExpr))
    (Δ : List TypeExpr) (a b : TypeExpr) : Check (fits active depth declaration Δ a b) := by
  cases declaration <;> unfold fits <;> exact exactTest _

variable (machine : Program n)

def observation (Γ Ω : List TypeExpr) (before after : Bindings) (action : Test) (want : Demand)
    (ids : List machine.Site) :
    Check (Performs machine typed Γ Ω before action want (.base after) after ids) := by
  cases ids with
  | cons => exact impossible (by intro h; cases h)
  | nil =>
    cases action with
    | fresh c term =>
      cases want with
      | fresh =>
        exact (exactTest (after ∈ (Inspection.fresh before c term).results)).via
          ⟨Performs.fresh,by intro h; cases h; assumption⟩
      | _ => exact impossible (by intro h; cases h)
    | relation j args =>
      cases want with
      | relation ts =>
        cases eq : args.offer after with
        | none =>
          exact impossible (by
            intro h
            cases h with
            | relation _ evidence =>
              obtain ⟨_,seen,_⟩ := evidence
              rw [eq] at seen
              contradiction)
        | some values =>
          exact ((exactTest (after ∈ readRelation machine j args before)).both
            (columns judge (Ω ++ Γ) values ts)).via (by
              constructor
              · rintro ⟨ok,sorts⟩
                exact .relation ok ⟨values,eq,sorts⟩
              · intro h
                cases h with
                | relation ok evidence =>
                  obtain ⟨_,seen,sorts⟩ := evidence
                  rw [eq] at seen
                  cases seen
                  exact ⟨ok,sorts⟩)
      | _ => exact impossible (by intro h; cases h)
    | _ => exact impossible (by intro h; cases h)

def call (Γ Ω : List TypeExpr) (before : Bindings) (action : Test) (want : Demand)
    (proof : Witness) (reply : Pattern) (matched after : Bindings) (ids : List machine.Site)
    (child : ∀ Δ a b request, Check (Fires machine typed (Δ ++ Γ) a b request proof reply ids)) :
    Check (Performs machine typed Γ Ω before action want
      (.premiseStep proof reply matched after) after ids) := by
  cases action with
  | solve names request =>
    cases request with
    | step depth declaration input output =>
      cases want with
      | call Δ a b =>
        cases e : send before names after input with
        | none =>
          exact impossible (by
            intro h
            cases h with
            | call _ seen _ _ _ => rw [e] at seen; contradiction)
        | some req =>
          exact ((scope Ω depth declaration Δ a b).both ((child Δ a b req).both
            (exactTest (matched ∈ output.read (enter before names after) reply ∧
              receive before names matched after = some after)))).via (by
              constructor
              · rintro ⟨ok,sub,m,r⟩
                exact .call ok e sub m r
              · intro h
                cases h with
                | call ok seen sub m r =>
                  rw [e] at seen
                  cases seen
                  exact ⟨ok,sub,m,r⟩)
      | _ => exact impossible (by intro h; cases h)
    | _ => exact impossible (by intro h; cases h)
  | _ => exact impossible (by intro h; cases h)

def eachMember (Γ Ω : List TypeExpr) (before : Bindings) (action : Test) (want : Demand)
    (ws : List Witness) (ids : List machine.Site)
    (body : ∀ Λ x a p d xs, Check (Traverse machine typed Γ (nested Ω Λ) Λ before x a p d xs ws ids)) :
    Check (Performs machine typed Γ Ω before action want (.forAll ws) before ids) := by
  cases action with
  | each depth c x p =>
    cases want with
    | each Λ a d =>
      cases e : before.lookup c with
      | none =>
        exact impossible (by intro h; cases h with | each eq _ _ => simp [e] at eq)
      | some coll =>
        cases coll with
        | collection k xs rest =>
          cases rest with
          | none =>
            let checked : Check (compatible Ω Λ depth) := by
              unfold compatible
              exact exactTest _
            exact (checked.both (body Λ x a p d xs)).via (by
              constructor
              · rintro ⟨shared,members⟩
                exact Performs.each e shared members
              · intro h
                cases h with
                | each eq shared members =>
                  rw [e] at eq
                  cases eq
                  exact ⟨shared,members⟩)
          | some => exact impossible (by intro h; cases h with | each eq _ _ => simp [e] at eq)
        | _ => exact impossible (by intro h; cases h with | each eq _ _ => simp [e] at eq)
    | _ => exact impossible (by intro h; cases h)
  | _ => exact impossible (by intro h; cases h)


/-- The last assignment carries the established types of every local,
including locals introduced by a premise. -/
theorem finalAvailable {Γ locals before ps ds ws last ids}
    (initial : available typed Γ locals before)
    (steps : Sequence machine typed Γ locals before ps ds ws last ids) :
    available typed Γ locals last := by
  induction ws generalizing before ps ds ids with
  | nil => cases steps; exact initial
  | cons _ _ ih =>
    cases steps with
    | cons _ supplied rest => exact ih supplied rest

abbrev Outputs (typing : Typing) :=
  ∀ f code, ResultFormation.Instruction typing f code

mutual
/-- Replay one rule at the next checked formation in preorder. -/
def replay (Γ : List TypeExpr) (a b : TypeExpr) (s t : Pattern)
    (w : Witness) (ids : List machine.Site)
    (outputs : Outputs typed := ResultFormation.prepare typed) :
    Check (Fires machine typed Γ a b s w t ids) :=
  match w,ids with
  | .rule index initial ws, i :: visits =>
    let f := machine.formation i
    let body := machine.code i
    let last := finish initial ws
    ((exactTest (index = (machine.index i).val ∧ a = f.input ∧ b = f.output)).both
      ((judge Γ s f.input).both
        ((exactTest (initial ∈ ScopedPatterns.run body.left s)).both
          ((((bindings judge Γ initial f.locals).both
              (sequence Γ f.locals initial body.tests f.premises ws visits outputs)).followedBy
            (fun done => (outputs f body.right).check Γ last
              (finalAvailable machine done.1 done.2) (fun x => judge Γ x f.output) t)).via
            and_assoc)))).via rule_iff.symm
  | .rule .., [] | .base ..,_ | .premiseStep ..,_ | .forAll ..,_ =>
    impossible (by intro h; cases h)
termination_by structural w

def perform (Γ Ω : List TypeExpr) (before : Bindings) (action : Test) (want : Demand)
    (w : Witness) (ids : List machine.Site)
    (outputs : Outputs typed := ResultFormation.prepare typed) :
    Check (Performs machine typed Γ Ω before action want w (returned before w) ids) :=
  match w with
  | .rule .. => impossible (by intro h; cases h)
  | .base after => observation judge machine Γ Ω before after action want ids
  | .premiseStep proof reply matched after =>
    call machine Γ Ω before action want proof reply matched after ids
      (fun Δ a b request => replay (Δ ++ Γ) a b request reply proof ids outputs)
  | .forAll ws => eachMember machine Γ Ω before action want ws ids
      (fun Λ x a p d xs => traverse Γ (nested Ω Λ) Λ before x a p d xs ws ids outputs)
termination_by structural w

def traverse (Γ Ω Λ : List TypeExpr) (before : Bindings) (x : String) (a : TypeExpr)
    (p : Test) (d : Demand) (xs : List Pattern) (ws : List Witness) (ids : List machine.Site)
    (outputs : Outputs typed := ResultFormation.prepare typed) :
    Check (Traverse machine typed Γ Ω Λ before x a p d xs ws ids) :=
  match ws,xs with
  | [], [] => by
    cases ids with
    | nil => exact known .nil
    | cons => exact impossible (by intro h; cases h)
  | w :: tail,el :: els =>
    ((judge (Λ ++ Γ) el a).both
      ((perform Γ Ω (bindParameter before x el) p d w (ids.take (count w)) outputs).both
        (traverse Γ Ω Λ before x a p d els tail (ids.drop (count w)) outputs))).via traversal_iff.symm
  | [], _ :: _ | _ :: _, [] => impossible (by intro h; cases h)
termination_by structural ws

def sequence (Γ : List TypeExpr) (locals : TypedOccurrences.Context) (before : Bindings)
    (ps : List Test) (ds : List Demand) (ws : List Witness) (ids : List machine.Site)
    (outputs : Outputs typed := ResultFormation.prepare typed) :
    Check (Sequence machine typed Γ locals before ps ds ws (finish before ws) ids) :=
  match ws,ps,ds with
  | [],[],[] => by
    cases ids with
    | nil =>
      exact (TypedOccurrences.residualTest judge Γ before locals).via
        ⟨fun h => .nil h,by intro ok; cases ok; assumption⟩
    | cons => exact impossible (by intro h; cases h)
  | w :: tail,p :: moreP,d :: moreD =>
    ((perform Γ [] before p d w (ids.take (count w)) outputs).both
      ((bindings judge Γ (returned before w) locals).both
        (sequence Γ locals (returned before w) moreP moreD tail
          (ids.drop (count w)) outputs))).via sequence_iff.symm
  | [],_::_,_ | [],[],_::_ | _::_,[],_ | _::_,_::_,[] => impossible (by intro h; cases h)
termination_by structural ws
end


open Mettapedia.GSLT.LanguageDef.ModuleSource
open TypedOccurrenceReader (Reading Annotations SortChoices)
open ModuleGrammar (Reader Entry Files)

section

variable {l : LanguageDef.Source} (r : Reading l)

/-- Untrusted data for one occurrence. All judgment forms and sorts
are reconstructed by the declaration reader. -/
structure Offer where
  position : Nat
  annotations : Annotations l := {}
  supplied : SortChoices (ParametricDecode.heads r.source.families) := []

def record (k : r.Selection) : Offer r :=
  ⟨k.position.val,k.annotations,k.supplied⟩

/-- Recheck the carrier choices against the actual written applications
in the source entry, before running the core proof. -/
def retains (e : Entry) (r : Reading l) (data : List (Offer r)) : Bool :=
  data.all fun o => e.retainsAt l o.position o.annotations.collections

theorem retains_iff (e : Entry) (ids : List r.Selection) :
    retains e r (ids.map (record r)) ↔ e.Respects r ids := by
  simp only [retains,List.all_eq_true,List.forall_mem_map,record,Entry.Respects,Entry.retainsAt_iff]

def accept (o : Offer r) : Option r.Selection :=
  if h : o.position < l.rewrites.length then
    match ok : r.checkAs ⟨o.position,h⟩ o.annotations o.supplied with
    | .error _ => none
    | .ok code => some ⟨⟨o.position,h⟩,o.annotations,o.supplied,code,ok⟩
  else none

theorem accept_iff (o : Offer r) (k : r.Selection) :
    accept r o = some k ↔ record r k = o := by
  constructor
  · intro h
    unfold accept at h
    split at h
    · split at h
      · contradiction
      · cases h; rfl
    · contradiction
  · rintro rfl
    rcases k with ⟨⟨i,hi⟩,a,ts,code,ok⟩
    unfold accept record
    simp only [dite_eq_left hi]
    split <;> rename_i eq <;> rw [ok] at eq
    · contradiction
    · cases eq; rfl

theorem accept_all (data : List (Offer r)) (ids : List r.Selection) :
    data.mapM (accept r) = some ids ↔ ids.map (record r) = data := by
  induction data generalizing ids with
  | nil => cases ids <;> simp
  | cons o tail ih =>
    rw [List.mapM_cons]
    cases ids with
    | nil => simp [Option.bind_eq_some_iff]
    | cons k ks =>
      simp [Option.bind_eq_some_iff,accept_iff,ih]

variable (env : RelationEnv) (free : FreeTypeContext)
    (Γ : List TypeExpr) (a b : TypeExpr) (s : Pattern) (w : Witness) (t : Pattern)

/-- A reader supplies one checked site per visit. There is no uniformity
requirement on two visits to the same declaration. -/
def verifyVisits {A : Type} {predicate : Typing}
    (judge : ∀ Δ p u, Check (predicate Δ p u)) (sites : Sites l) (choose : A → Option sites.Site)
    (data : List A) (outputs : Outputs predicate := ResultFormation.prepare predicate) :
    Check (∃ tr : TypedOccurrences.WithTyping.Trace env l sites predicate Γ a b s w t,
      data.mapM choose = some (visits tr)) :=
  match data.mapM choose with
  | none => impossible (by rintro ⟨_,h⟩; contradiction)
  | some ids =>
    (replay judge (compile env sites) Γ a b s t w ids outputs).via (by
      rw [exact_trace]
      exact exists_congr fun tr => by rw [Option.some.injEq,eq_comm])

/-- A finite replay at the selected bound for implicit types. -/
def verify (data : List (Offer r)) (level : Nat) : Bool :=
  (verifyVisits env Γ a b s w t (OpenTypingSearch.typed l free) r.sites (accept r) data
      (ResultFormation.Sorted.prepare l free)).run level

theorem verify_sound {data : List (Offer r)} {level : Nat}
    (ok : verify r env free Γ a b s w t data level = true) :
    ∃ tr : TypedOccurrences.Trace env l r.sites free Γ a b s w t,
      (visits tr).map (record r) = data := by
  obtain ⟨tr,h⟩ := (verifyVisits env Γ a b s w t (OpenTypingSearch.typed l free) r.sites (accept r) data
      (ResultFormation.Sorted.prepare l free)).sound level ok
  exact ⟨tr,(accept_all r _ _).mp h⟩

theorem verify_complete (tr : TypedOccurrences.Trace env l r.sites free Γ a b s w t) :
    ∃ n, ∀ m ≥ n, verify r env free Γ a b s w t ((visits tr).map (record r)) m = true := by
  exact (verifyVisits env Γ a b s w t (OpenTypingSearch.typed l free) r.sites (accept r) _
      (ResultFormation.Sorted.prepare l free)).complete
    ⟨tr,(accept_all r _ _).mpr rfl⟩

theorem verify_iff (data : List (Offer r)) :
    (∃ n, verify r env free Γ a b s w t data n = true) ↔
      ∃ tr : TypedOccurrences.Trace env l r.sites free Γ a b s w t,
        (visits tr).map (record r) = data := by
  constructor
  · rintro ⟨_,ok⟩
    exact verify_sound r env free Γ a b s w t ok
  · rintro ⟨tr,rfl⟩
    obtain ⟨n,h⟩ := verify_complete r env free Γ a b s w t tr
    exact ⟨n,h n le_rfl⟩

/-- Recognition at a particular module entry. A formation checked
only on the projected syntax can forget a required carrier. -/
def verifySource (e : Entry) (data : List (Offer r)) (level : Nat) : Bool :=
  retains e r data && verify r env free Γ a b s w t data level

theorem verifySource_sound (e : Entry) {data : List (Offer r)} {level : Nat}
    (ok : verifySource r env free Γ a b s w t e data level = true) :
    ∃ tr : TypedOccurrences.Trace env l r.sites free Γ a b s w t,
      e.Respects r (visits tr) ∧ (visits tr).map (record r) = data := by
  obtain ⟨kept,seen⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨tr,rfl⟩ := verify_sound r env free Γ a b s w t seen
  exact ⟨tr,(retains_iff r e _).mp kept,rfl⟩

theorem verifySource_complete (e : Entry) (tr : TypedOccurrences.Trace env l r.sites free Γ a b s w t)
    (kept : e.Respects r (visits tr)) :
    ∃ n, ∀ m ≥ n, verifySource r env free Γ a b s w t e ((visits tr).map (record r)) m = true := by
  obtain ⟨n,accepted⟩ := verify_complete r env free Γ a b s w t tr
  exact ⟨n,fun m le => Bool.and_eq_true_iff.mpr ⟨(retains_iff r e _).mpr kept,accepted m le⟩⟩

theorem verifySource_iff (e : Entry) (data : List (Offer r)) :
    (∃ n, verifySource r env free Γ a b s w t e data n = true) ↔
      ∃ tr : TypedOccurrences.Trace env l r.sites free Γ a b s w t,
        e.Respects r (visits tr) ∧ (visits tr).map (record r) = data := by
  constructor
  · rintro ⟨_,ok⟩
    exact verifySource_sound r env free Γ a b s w t e ok
  · rintro ⟨tr,kept,rfl⟩
    obtain ⟨n,h⟩ := verifySource_complete r env free Γ a b s w t e tr kept
    exact ⟨n,h n le_rfl⟩

theorem replay_raw (select : Nat → Bool) {data : List (Offer r)} {level : Nat}
    (ok : verify r env free Γ a b s w t data level = true) :
    ScopedContexts.fires .presentation select (ScopedContexts.compile env l) s w t ∧
      checkStep env l s w = some t ∧ HasType l free Γ s a ∧ HasType l free Γ t b := by
  obtain ⟨tr,_⟩ := verify_sound r env free Γ a b s w t ok
  have step : TypedOccurrences.Step env l r.sites free Γ a b s w t := ⟨tr⟩
  exact ⟨(ScopedContexts.fires_iff env l .presentation select s w t).mpr (step.valid (fun _ => rfl)),
    step.replays (fun _ => rfl),step.typed⟩

end



section
variable (R : Reader) (input : Files String) (policy : ApplicationPolicy)
  (rounds : Nat) {es : List (Reader.Parse × Entry)}
  (E : Entry) (declared : List LogicRelationDecl) (reading : Reading E.language)
  (env : RelationEnv) (free : FreeTypeContext)
  (Γ : List TypeExpr) (a b : TypeExpr) (s : Pattern) (w : Witness) (t : Pattern)

/-- A completed chart plus checkable visit instructions recognizes
exactly the derivations of the selected source. The same proof applies
when a single declaration is used at two different sorts. -/
theorem catalogue_iff (done : R.entries rounds input policy = some es)
    (data : List (Offer reading)) :
    (∃ p n, (p,E) ∈ es ∧ TypedOccurrenceReader.read E.language declared = .ok reading ∧
        verifySource reading env free Γ a b s w t E data n = true) ↔
      R.Selects input policy E ∧ reading.standalone declared ∧
      ∃ tr : TypedOccurrences.Trace env E.language reading.sites free Γ a b s w t,
        E.Respects reading (visits tr) ∧ (visits tr).map (record reading) = data := by
  rw [← verifySource_iff, ← R.entries_iff rounds done,
    ← Entry.reading_iff ⟨E.language,declared⟩ reading]
  constructor
  · rintro ⟨p,n,present,checked,test⟩
    exact ⟨⟨p,present⟩,checked,n,test⟩
  · rintro ⟨⟨p,present⟩,checked,n,test⟩
    exact ⟨p,n,present,checked,test⟩

end



section
variable (R : Reader) (input : Files String) (policy : ApplicationPolicy)
  (rounds : Nat) {es : List (Reader.Parse × Entry)}
  (declared : List LogicRelationDecl)
  (env : RelationEnv) (free : FreeTypeContext)
  (Γ : List TypeExpr) (a b : TypeExpr) (s : Pattern) (w : Witness) (t : Pattern)

/-- A receipt is interpreted in the vocabulary of each candidate
module. The only data supplied by the caller are the ordinary witness
and one sort annotation per visited site. -/
abbrev Receipts := ∀ (e : Entry) (r : Reading e.language), List (Offer r)

def accepted (receipts : Receipts) (level : Nat) (e : Entry) : Bool :=
  match TypedOccurrenceReader.read e.language declared with
  | .error _ => false
  | .ok r => verifySource r env free Γ a b s w t e (receipts e r) level

def answers (receipts : Receipts) (level : Nat) : Option (List (Reader.Parse × Entry)) :=
  (R.entries rounds input policy).map fun entries =>
    entries.filter (fun x => accepted declared env free Γ a b s w t receipts level x.2)

/-- The successful parses remain identifiable even when different
parses issue textually equal programs. -/
theorem answers_iff (done : R.entries rounds input policy = some es)
    (receipts : Receipts) (p : Reader.Parse) (e : Entry) :
    (∃ n emitted, answers R input policy rounds declared env free Γ a b s w t receipts n =
        some emitted ∧ (p,e) ∈ emitted) ↔
      R.entry input policy p = some e ∧
      ∃ (r : Reading e.language), r.standalone declared ∧
        ∃ tr : TypedOccurrences.Trace env e.language r.sites free Γ a b s w t,
          e.Respects r (visits tr) ∧ (visits tr).map (record r) = receipts e r := by
  constructor
  · rintro ⟨n,out,seen,mem⟩
    rw [answers,done] at seen
    obtain rfl := Option.some.inj seen
    obtain ⟨inChart,ok⟩ := List.mem_filter.mp mem
    refine ⟨(R.entry_mem rounds done p e).mp inChart,?_⟩
    change accepted declared env free Γ a b s w t receipts n e = true at ok
    unfold accepted at ok
    split at ok
    · contradiction
    · rename_i r h
      exact ⟨r,(Entry.reading_iff ⟨e.language,declared⟩ r).mp h,
        verifySource_sound r env free Γ a b s w t e ok⟩
  · rintro ⟨member,r,same,tr,kept,exactly⟩
    obtain ⟨n,ok⟩ := verifySource_complete r env free Γ a b s w t e tr kept
    rw [exactly] at ok
    refine ⟨n,_,by rw [answers,done]; rfl, List.mem_filter.mpr
      ⟨(R.entry_mem rounds done p e).mpr member,?_⟩⟩
    change accepted declared env free Γ a b s w t receipts n e = true
    have read : TypedOccurrenceReader.read e.language declared = .ok r :=
      (Entry.reading_iff ⟨e.language,declared⟩ r).mpr same
    rw [accepted,read]
    exact ok n le_rfl

end


end Mettapedia.GSLT.Compilation.Correctness.ModuleReplay
