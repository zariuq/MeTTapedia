module

public import Mettapedia.GSLT.Compilation.Correctness.ParametricContext

/-!
# Families at parametric rule ordinals

Each original ordinal has one family of choices. It always includes
the native reading. Contextual alternatives change exactly the chosen
rule, leaving all other declarations, including their path premises,
where they were. The ordinary spelling has to recover the full original
typed scheme before adding context or choosing collection heads.

At the selected position the parametric inference checker validates
every choice. A visit contains its resulting intrinsic terms, the
sort vector that produced them and a replay of the operation groups.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ParametricVisits

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations Rule heads)
open FamilyFormation (Position Site)
open SortEvidence (Groups replayRule)

variable (fs : List ParametricDecode.Family) (d : Declarations (heads fs))

inductive Choice (s : Scheme (heads fs) Rule) where
  | native
  | contextual (o : Offer fs d) (out : Raw fs) (checked : check fs d s o = some out)
      (changed : extend out ≠ s.body)

variable {fs d} {s : Scheme (heads fs) Rule}

def Choice.scheme : Choice fs d s → Scheme (heads fs) Rule
  | .native => s
  | .contextual _ out _ _ => ⟨s.names,s.distinct,extend out⟩

theorem Choice.names (c : Choice fs d s) : c.scheme.names = s.names := by cases c <;> rfl

theorem Choice.label (c : Choice fs d s) : c.scheme.body.label = s.body.label := by
  cases c with
  | native => rfl
  | contextual _ _ ok _ => exact ((check_iff ..).mp ok).label

theorem Choice.path (c : Choice fs d s) {bs ends x y}
    (seen : .proving .path bs ends x y ∈ s.body.hypotheses) : c = .native := by
  cases c with
  | native => rfl
  | contextual _ _ ok _ =>
    obtain ⟨_,_,_,_,read,_⟩ := ((check_iff ..).mp ok).origin
    rw [path_fixed seen] at read
    contradiction

variable (fs d s)

def select (o : Offer fs d) : Option (Choice fs d s) :=
  match checked : check fs d s o with
  | none => none
  | some out =>
    if changed : extend out ≠ s.body then some (.contextual o out checked changed) else none

def choicesAt (scope : Option (List String)) (n : Nat) : List (Choice fs d s) :=
  .native :: (offersAt fs d scope s n).filterMap (select fs d s)

def choices := choicesAt fs d s none

variable {fs d s}

theorem Choice.eventually (c : Choice fs d s) : ∃ k, ∀ n ≥ k, c ∈ choices fs d s n := by
  cases c with
  | native => exact ⟨0,fun _ _ => List.mem_cons_self⟩
  | contextual o out ok changed =>
    obtain ⟨k,ready⟩ := offered fs d ok
    refine ⟨k,fun n le => List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨o,ready n le,?_⟩)⟩
    unfold select
    split <;> rename_i result
    · rw [ok] at result; contradiction
    · obtain rfl := Option.some.inj (result.symm.trans ok)
      rw [dite_eq_left changed]

variable {i : Position d}

def install (i : Position d) (c : Choice fs d (d.rules.get i)) :=
  {d with rules := match c with
    | .native => d.rules
    | .contextual .. => d.rules.set i.val c.scheme}

def position (i : Position d) (c : Choice fs d (d.rules.get i)) :
    Position (install i c) := ⟨i.val,by cases c <;> simp [install]⟩

theorem at_position (c : Choice fs d (d.rules.get i)) :
    (install i c).rules.get (position i c) = c.scheme := by
  cases c <;> simp [install,position,Choice.scheme]

theorem unchanged (c : Choice fs d (d.rules.get i)) (j : Nat) (other : j ≠ i.val) :
    (install i c).rules[j]? = d.rules[j]? := by
  cases c with
  | native => rfl
  | contextual => exact List.getElem?_set_ne (Ne.symm other)

theorem identity (i : Position d) : install i (.native (fs := fs)) = d := rfl

structure Visit (fs : List ParametricDecode.Family) (d : Declarations (heads fs)) (i : Position d) where
  choice : Choice fs d (d.rules.get i)
  site : Site (install i choice)
  index : site.position = position i choice
  groups : Groups
  checked : replayRule (install i choice) ((install i choice).rules.get site.position)
    site.arguments = .ok groups

namespace Visit

variable (v : Visit fs d i)

abbrev rule := (install i v.choice).rules.get v.site.position

theorem actual : v.rule = v.choice.scheme := by
  unfold rule
  rw [v.index,at_position]

theorem ordinal :
    v.site.position.val = i.val ∧ v.rule.body.label = (d.rules.get i).body.label ∧
      v.rule.names = (d.rules.get i).names := by
  rw [v.actual]
  exact ⟨congrArg Fin.val v.index,v.choice.label,v.choice.names⟩

theorem formed :
    FamilyFormation.Formed (install i v.choice) v.site.position v.site.arguments v.site.body :=
  (FamilyFormation.validate_iff ..).mp v.site.checked

theorem original_path {bs ends x y}
    (seen : .proving .path bs ends x y ∈ (d.rules.get i).body.hypotheses) :
    install i v.choice = d ∧ v.rule = d.rules.get i := by
  rw [v.actual,v.choice.path seen]
  exact ⟨identity i,rfl⟩

/-- A step at the same scope may happen to have the same endpoints,
but it cannot stand in for the path at this position. -/
theorem path_not_step {j : Nat} {bs ends x y}
    (seen : (d.rules.get i).body.hypotheses[j]? = some (.proving .path bs ends x y)) :
    ∀ q : Scheme (heads fs) Rule, ∀ ds pair p r,
      q.body.hypotheses[j]? = some (.proving (.holds .step) ds pair p r) → v.rule ≠ q := by
  intro q ds pair p r step same
  have fixed : q = d.rules.get i := same.symm.trans (v.original_path (List.mem_of_getElem? seen)).2
  clear same
  subst q
  rw [seen] at step
  cases Option.some.inj step

def replay := replayRule (install i v.choice) v.rule v.site.arguments

end Visit

variable (fs d i)

def accept (c : Choice fs d (d.rules.get i)) (site : Site (install i c)) : Option (Visit fs d i) :=
  if atSite : site.position = position i c then
    match h : replayRule (install i c) ((install i c).rules.get site.position) site.arguments with
    | .error _ => none
    | .ok gs => some ⟨c,site,atSite,gs,h⟩
  else none

def atLevel (n : Nat) :=
  (choices fs d (d.rules.get i) n).flatMap fun c =>
    (SortEnumeration.sites fs (install i c) (position i c) n).filterMap (accept fs d i c)

variable {fs d i}

def Choice.visible {s : Scheme (heads fs) Rule} (scope : Option (List String)) :
    Choice fs d s → Bool
  | .native => true
  | .contextual o .. => o.visible fs d scope

theorem choicesAt_iff {s : Scheme (heads fs) Rule} {scope n} {c : Choice fs d s} :
    c ∈ choicesAt fs d s scope n ↔ c ∈ choices fs d s n ∧ c.visible scope := by
  have fixed : ∀ o, select fs d s o = some c → c.visible scope = o.visible fs d scope := by
    intro o ok
    unfold select at ok
    split at ok
    · contradiction
    · split at ok
      · cases ok; rfl
      · contradiction
  simp only [choices, choicesAt, List.mem_cons, List.mem_filterMap, offersAt_iff fs d scope]
  constructor
  · rintro (rfl | ⟨o,⟨used,seen⟩,chosen⟩)
    · exact ⟨.inl rfl,rfl⟩
    · exact ⟨.inr ⟨o,used,chosen⟩,(fixed o chosen).trans seen⟩
  · rintro ⟨rfl | ⟨o,used,chosen⟩,seen⟩
    · exact .inl rfl
    · exact .inr ⟨o,⟨used,(fixed o chosen).symm.trans seen⟩,chosen⟩

structure LiteralScope where
  allowed : List String
  marked : List String

/-- Two literals in a collection update share their operation. This
condition belongs to the rule and leaves a directional judgment free
to relate different carriers. -/
def Choice.paired {s : Scheme (heads fs) Rule} (scope : LiteralScope) (c : Choice fs d s) :=
  match s.body.goal,c.scheme.body.goal with
  | .rewriting l r, .rewriting x y | .equation l r, .equation x y =>
    ResolvedCollections.paired (literals fs d) (some scope.allowed) scope.marked l r x y
  | _,_ => true

def Choice.licensed {s : Scheme (heads fs) Rule} (scope : LiteralScope) (c : Choice fs d s) :=
  c.visible (some scope.allowed) ∧ c.paired scope

def atLevelIn (fs d i) (scope : LiteralScope) (n : Nat) :=
  ((choicesAt fs d (d.rules.get i) (some scope.allowed) n).filter (Choice.paired scope)).flatMap fun c =>
    (SortEnumeration.sites fs (install i c) (position i c) n).filterMap (accept fs d i c)

/-- Scope is used before enumerating solutions. Every native or
contextual solution still has its original ordinal and replay proof. -/
theorem atLevelIn_iff {scope n} {v : Visit fs d i} :
    v ∈ atLevelIn fs d i scope n ↔ v ∈ atLevel fs d i n ∧ v.choice.licensed scope := by
  have fixed : ∀ c site, accept fs d i c site = some v → v.choice = c := by
    intro c site ok
    unfold accept at ok
    split at ok
    · split at ok
      · contradiction
      · cases ok; rfl
    · contradiction
  simp only [atLevel,atLevelIn,List.mem_flatMap,List.mem_filterMap,List.mem_filter,choicesAt_iff]
  constructor
  · rintro ⟨c,⟨⟨here,seen⟩,pair⟩,x,mem,ok⟩
    exact ⟨⟨c,here,x,mem,ok⟩,by rw [fixed c x ok]; exact ⟨seen,pair⟩⟩
  · rintro ⟨⟨c,used,x,mem,ok⟩,seen⟩
    rw [fixed c x ok] at seen
    exact ⟨c,⟨⟨used,seen.1⟩,seen.2⟩,x,mem,ok⟩

theorem Visit.eventually (v : Visit fs d i) : ∃ k, ∀ n ≥ k, v ∈ atLevel fs d i n := by
  obtain ⟨j,selected⟩ := v.choice.eventually
  obtain ⟨k,found⟩ := SortEnumeration.issued fs (install i v.choice) v.site
  rw [v.index] at found
  refine ⟨max j k,fun n le => List.mem_flatMap.mpr
    ⟨v.choice,selected n ((Nat.le_max_left ..).trans le),
      List.mem_filterMap.mpr ⟨v.site,found n ((Nat.le_max_right ..).trans le),?_⟩⟩⟩
  unfold accept
  rw [dite_eq_left v.index]
  split <;> rename_i result
  · rw [v.checked] at result; contradiction
  · cases Except.ok.inj (result.symm.trans v.checked)
    rfl

theorem Visit.eventuallyIn (v : Visit fs d i) (scope : LiteralScope) :
    (∃ k, ∀ n ≥ k, v ∈ atLevelIn fs d i scope n) ↔ v.choice.licensed scope := by
  constructor
  · rintro ⟨k,seen⟩
    exact (atLevelIn_iff.mp (seen k (Nat.le_refl k))).2
  · intro seen
    obtain ⟨k,h⟩ := v.eventually
    exact ⟨k,fun n le => atLevelIn_iff.mpr ⟨h n le,seen⟩⟩

theorem Visit.literal_update {v : Visit fs d i} {scope n}
    (used : v ∈ atLevelIn fs d i scope n) {k xs ys a b left right}
    (written : (d.rules.get i).body.goal = .rewriting (.collection k xs a) (.collection k ys b))
    (issued : v.rule.body.goal = .rewriting left right) :
    ResolvedCollections.carrierHead left = ResolvedCollections.carrierHead right := by
  have pair := (atLevelIn_iff.mp used).2.2
  rw [v.actual] at issued
  unfold Choice.paired at pair
  rw [written,issued] at pair
  simp [ResolvedCollections.paired] at pair
  exact pair.1

#print axioms Visit.literal_update
#print axioms atLevelIn_iff
#print axioms Visit.eventuallyIn

/-- A native citation checked in the original vocabulary recurs with
its complete formation, arguments and operation groups. -/
def existing (s : Site d) {gs}
    (ok : replayRule d (d.rules.get s.position) s.arguments = .ok gs) : Visit fs d s.position :=
  ⟨.native,s,rfl,gs,ok⟩

theorem included (s : Site d) {gs}
    (ok : replayRule d (d.rules.get s.position) s.arguments = .ok gs) :
    ∃ k, ∀ n ≥ k, existing s ok ∈ atLevel fs d s.position n :=
  (existing s ok).eventually

#print axioms included
#print axioms Visit.path_not_step
#print axioms unchanged
#print axioms Visit.formed
#print axioms Visit.ordinal
#print axioms Visit.original_path
#print axioms Visit.eventually

/-- Choose one receipt at every ordinal. The resulting program is a
single parametric signature, with the original number of rules. -/
abbrev Assignment (fs : List ParametricDecode.Family) (d : Declarations (heads fs)) :=
  ∀ i, Visit fs d i

def linked (v : Assignment fs d) :=
  {d with rules := (List.finRange d.rules.length).map fun i => (v i).choice.scheme}

theorem size (v : Assignment fs d) : (linked v).rules.length = d.rules.length := by
  simp [linked]

theorem selected (v : Assignment fs d) (i : Position d) :
    (linked v).rules[i.val]? = some (v i).rule := by
  rw [Visit.actual]
  simp [linked,i.isLt]
  apply congrArg (fun j => (v j).choice.scheme)
  exact List.getElem_finRange _

theorem paths (v : Assignment fs d) {i : Position d} {bs ends x y}
    (seen : .proving .path bs ends x y ∈ (d.rules.get i).body.hypotheses) :
    (linked v).rules[i.val]? = some (d.rules.get i) := by
  rw [selected v i,((v i).original_path seen).2]

theorem replay_linked (v : Assignment fs d) (i : Position d) :
    replayRule (linked v) (v i).rule (v i).site.arguments = .ok (v i).groups := by
  exact (v i).checked

private theorem forms {D : Declarations (heads fs)} {j : Position D} {ts gs}
    (ok : replayRule D (D.rules.get j) ts = .ok gs) :
    ∃ b, FamilyFormation.Formed D j ts b := by
  unfold replayRule at ok
  simp only [bind,Except.bind] at ok
  split at ok
  · contradiction
  · rename_i p typed
    split at ok
    · contradiction
    · rename_i uses read
      split at ok
      · contradiction
      · rename_i b terms
        refine ⟨b,⟨p,typed,(FamilyFormation.solved_iff ..).mpr ?_⟩,terms⟩
        by_contra bad
        simp only [SortEvidence.groups,ite_eq_right bad] at read
        contradiction

/-- All the independently recovered rules are valid simultaneously.
A sibling supplies proofs after admission, never new sort assumptions. -/
theorem admissible (v : Assignment fs d) : FamilyFormation.Admissible (linked v) := by
  intro j
  let i : Position d := ⟨j.val,j.isLt.trans_eq (size v)⟩
  have same : (v i).rule = (linked v).rules.get j :=
    Option.some.inj ((selected v i).symm.trans (List.getElem?_eq_getElem j.isLt))
  have ok : ∃ ts gs, replayRule (linked v) ((linked v).rules.get j) ts = .ok gs := by
    rw [← same]
    exact ⟨_,_,replay_linked v i⟩
  obtain ⟨ts,gs,read⟩ := ok
  exact ⟨ts,forms read⟩

#print axioms paths
#print axioms replay_linked
#print axioms admissible

def complete (fs : List ParametricDecode.Family) (d : Declarations (heads fs)) (n : Nat) :=
  (List.finRange d.rules.length).all fun i => !(atLevel fs d i n).isEmpty

theorem complete_iff {n} : complete fs d n ↔ ∀ i, ∃ v, v ∈ atLevel fs d i n := by
  simp [complete,List.all_eq_true]
  exact ⟨fun h i => List.exists_mem_of_ne_nil _ (h i),
    fun h i => let ⟨_,m⟩ := h i; List.ne_nil_of_mem m⟩

theorem cofinal :
    Nonempty (Assignment fs d) ↔ ∃ k, ∀ n ≥ k, complete fs d n := by
  constructor
  · rintro ⟨v⟩
    obtain ⟨k,ready⟩ := SortEnumeration.together
      (xs := List.finRange d.rules.length) (P := fun i n => v i ∈ atLevel fs d i n)
      (fun i _ => (v i).eventually)
    exact ⟨k,fun n le => complete_iff.mpr fun i => ⟨v i,ready n le i (List.mem_finRange i)⟩⟩
  · rintro ⟨k,full⟩
    exact ⟨fun i => (complete_iff.mp (full k le_rfl) i).choose⟩

/-- A successful finite check gives one common typed program. Each
derivation comes from the alternatives listed at that same level. -/
theorem of_complete {n : Nat} (ok : complete fs d n) :
    ∃ v : Assignment fs d, (∀ i, v i ∈ atLevel fs d i n) ∧
      FamilyFormation.Admissible (linked v) ∧
      ∀ i, replayRule (linked v) (v i).rule (v i).site.arguments = .ok (v i).groups := by
  let v : Assignment fs d := fun i => (complete_iff.mp ok i).choose
  exact ⟨v,fun i => (complete_iff.mp ok i).choose_spec,admissible v,replay_linked v⟩

#print axioms of_complete
#print axioms cofinal

end Mettapedia.GSLT.Compilation.Correctness.ParametricVisits
