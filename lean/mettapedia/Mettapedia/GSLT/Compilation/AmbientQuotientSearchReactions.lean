module

public import Mettapedia.GSLT.Compilation.AmbientQuotientSearchLabels

/-!
# Searching for a primitive reaction at an unspecified ambient location

An in/out/open/communication query can leave the chain of structural rules
unobserved. The source semantics existentially locates a primitive witness
under parallel, restriction and ambient congruence. This search expands each
requested primitive into its possible site paths up to the budget. Every
specified primitive still consumes exactly one reaction, at any nesting depth.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.AmbientQuotientSearch.Reactions
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Witness)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Labels (ReactionLabel)

inductive Mobility where | enter | exit | «open»
  deriving DecidableEq, Repr
inductive MobileComm where | move (m : Mobility) | name | capability
  deriving DecidableEq, Repr

def Mobility.ordinal : Mobility → Nat | .enter => 0 | .exit => 1 | .open => 2
def MobileComm.ordinal : MobileComm → Nat | .move m => m.ordinal | .name => 3 | .capability => 4

/-- Surround one primitive reaction by its actual ordered congruence witnesses. -/
def located (rule : Nat) (context : List Nat) : ReactionLabel :=
  context.foldr ReactionLabel.under (.rule rule)

def placements (congruences : List Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => [] :: congruences.flatMap (fun i => (placements congruences k).map (i :: ·))

theorem mem_placements (congruences : List Nat) (context : List Nat) (k : Nat) :
    context ∈ placements congruences k ↔ context ⊆ congruences ∧ context.length ≤ k := by
  induction k generalizing context with
  | zero => cases context <;> simp [placements]
  | succ k ih =>
    cases context with
    | nil => simp [placements]
    | cons i rest =>
      simp only [placements,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map,
        List.cons.injEq,List.length_cons,Nat.succ_le_succ_iff,List.cons_subset]
      constructor
      · rintro ⟨j,mem,c,h,rfl,rfl⟩
        obtain ⟨all,le⟩ := (ih c).mp h
        exact ⟨⟨mem,all⟩,le⟩
      · rintro ⟨⟨mem,all⟩,le⟩
        exact ⟨i,mem,rest,(ih rest).mpr ⟨all,le⟩,rfl,rfl⟩

variable {Kind Label : Type} {L : LanguageDef.Source} {reading : LanguageReading}

def Refines (ordinal : Kind → Nat) (congruences : List Nat) (kind : Kind) (label : ReactionLabel) : Prop :=
  ∃ sites ⊆ congruences, label = located (ordinal kind) sites

def Step (ordinal : Kind → Nat) (congruences : List Nat) (s : Pattern) (kind : Kind) (t : Pattern) : Prop :=
  ∃ label, Refines ordinal congruences kind label ∧
    (referenceStructure RelationEnv.empty L reading).step s label.toLabel t

def expand (ordinal : Kind → Nat) (congruences : List Nat) (k : Nat) : List Kind → List (List ReactionLabel)
  | [] => [[]]
  | kind::word => (placements congruences k).flatMap fun site =>
    (expand ordinal congruences k word).map (located (ordinal kind) site :: ·)

private theorem refine_of_mem {ordinal : Kind → Nat} {congruences : List Nat} {k : Nat}
    {word : List Kind} {labels : List ReactionLabel} (offered : labels ∈ expand ordinal congruences k word)
    {x y : Pattern} (path : Profile.Path (fun a (l : ReactionLabel) b =>
      (referenceStructure RelationEnv.empty L reading).step a l.toLabel b) labels x y) :
    Profile.Path (Step (L := L) (reading := reading) ordinal congruences) word x y := by
  induction word generalizing labels x y with
  | nil => obtain rfl := List.mem_singleton.mp offered; cases path; exact .nil _
  | cons kind rest ih =>
    obtain ⟨site,offeredSite,more,next,rfl⟩ := List.mem_flatMap.mp offered |>.imp fun _ => And.imp_right List.mem_map.mp
    cases path with
    | cons edge tail => exact .cons ⟨_,⟨site,((mem_placements _ _ _).mp offeredSite).1,rfl⟩,edge⟩ (ih next tail)

private theorem path_refines {ordinal : Kind → Nat} {congruences : List Nat} {s t : Pattern} {word : List Kind}
    (path : Profile.Path (Step (L := L) (reading := reading) ordinal congruences) word s t) :
    ∃ labels, Profile.Path (fun a (l : ReactionLabel) b =>
      (referenceStructure RelationEnv.empty L reading).step a l.toLabel b) labels s t ∧
      ∃ bound, ∀ k ≥ bound, labels ∈ expand ordinal congruences k word := by
  induction path with
  | nil => exact ⟨[],.nil _,0,fun _ _ => .head _⟩
  | cons step _ ih =>
    obtain ⟨label,⟨site,allowed,rfl⟩,edge⟩ := step
    obtain ⟨tail,rest,b,sufficient⟩ := ih
    refine ⟨_::tail,.cons edge rest,max site.length b,fun k hk => List.mem_flatMap.mpr ?_⟩
    exact ⟨site,(mem_placements _ _ _).mpr ⟨allowed,(le_max_left ..).trans hk⟩,
      List.mem_map.mpr ⟨tail,sufficient k ((le_max_right ..).trans hk),rfl⟩⟩

variable (F : Profile Label L reading) (ordinal : Kind → Nat) (congruences : List Nat)

def search (budget : Nat) (word : List Kind) (s : Pattern) : List Pattern :=
  ((expand ordinal congruences budget word).flatMap (fun witnessLabels => Labels.runAt F budget witnessLabels s)).eraseDups

theorem search_exact (states : ∀ {x}, F.domain x = true → IsState x) (reference : reading.rules = .reference)
    (agreement : Labels.Agrees F)
    (plain : Label) (plain_is : F.label plain = .any) (word : List Kind) {s z : Pattern} (good : F.domain s = true) :
    (∃ k, z ∈ search F ordinal congruences k word s) ↔
      ∃ t, Profile.Path (Step (L := L) (reading := reading) ordinal congruences) word s t ∧ F.canon t = z := by
  constructor
  · rintro ⟨k,member⟩
    obtain ⟨labels,offered,found⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp member)
    obtain ⟨t,p,eq⟩ := Labels.run_sound F states reference agreement good k labels found
    exact ⟨t,refine_of_mem offered p,eq⟩
  · rintro ⟨t,path,rfl⟩
    obtain ⟨labels,sited,b,offered⟩ := path_refines path
    obtain ⟨c,checked⟩ := Labels.run_eventually F reference agreement plain plain_is good sited
    exact ⟨max b c,List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨labels,offered _ (le_max_left ..),
      checked _ (le_max_right ..)⟩)⟩

def inPremise (congruences : List Nat) (read : Witness → Bool) : Witness → Bool
  | .rule i _ premises => congruences.contains i && (premiseStepsList premises).any read
  | _ => false

/-- Inspect an actual reference witness, stopping at the named primitive.
Only the premise steps of the selected congruence rules can hide it. -/
def observes (congruences : List Nat) (ordinal : Nat) : Nat → Witness → Bool
  | 0,w => (StepLabel.rule ordinal).admits w
  | depth+1,w =>
    (StepLabel.rule ordinal).admits w || inPremise congruences (observes congruences ordinal depth) w

private theorem nested (congruences : List Nat) (ordinal depth : Nat) (w : Witness)
    (ih : ∀ w, observes congruences ordinal depth w = true ↔
      ∃ site ∈ placements congruences depth, (located ordinal site).toLabel.admits w = true) :
    inPremise congruences (observes congruences ordinal depth) w = true ↔
      ∃ i ∈ congruences, ∃ tail ∈ placements congruences depth,
        (located ordinal (i :: tail)).toLabel.admits w = true := by
  cases w <;> simp only [inPremise,located,List.foldr_cons,ReactionLabel.toLabel,StepLabel.admits,Bool.false_eq_true,
    Bool.and_eq_true,List.any_eq_true,List.contains_iff_mem,beq_iff_eq,exists_false,and_false]
  rename_i i _ ps
  constructor
  · rintro ⟨allowed,c,child,yes⟩
    obtain ⟨tail,offered,accept⟩ := (ih c).mp yes
    exact ⟨i,allowed,tail,offered,rfl,c,child,accept⟩
  · rintro ⟨j,allowed,tail,offered,rfl,c,child,accept⟩
    exact ⟨allowed,c,child,(ih c).mpr ⟨tail,offered,accept⟩⟩

theorem observes_iff (c : List Nat) (ord k : Nat) (w : Witness) :
    observes c ord k w = true ↔ ∃ site ∈ placements c k, (located ord site).toLabel.admits w = true := by
  induction k generalizing w with
  | zero => simp [placements,observes,located,ReactionLabel.toLabel]
  | succ k ih =>
    rw [observes,Bool.or_eq_true_iff,nested c ord k w ih]
    constructor
    · rintro (root | ⟨i,inside,tail,ok,here⟩)
      · exact ⟨[],.head _,root⟩
      · exact ⟨i :: tail,.tail _ (List.mem_flatMap.mpr ⟨i,inside,List.mem_map_of_mem ok⟩),here⟩
    · rintro ⟨site,offered,here⟩
      rcases List.mem_cons.mp offered with rfl | parents
      · exact Or.inl here
      · obtain ⟨i,allowed,tail,ok,rfl⟩ := List.mem_flatMap.mp parents |>.imp fun _ => And.imp_right List.mem_map.mp
        exact Or.inr ⟨i,allowed,tail,ok,here⟩

/-- Read each firing witness once per supplied representative. The site
depth and the recursive-premise fuel are independent bounds. -/
def fromPool (pool : List Pattern) (fuel siteDepth : Nat) (kind : Kind) (s : Pattern) :=
  Labels.checkedTargets F pool fuel (observes congruences (ordinal kind) siteDepth) s

theorem fromPool_iff (pool : List Pattern) (fuel siteDepth : Nat) (kind : Kind) (s t : Pattern) :
    t ∈ fromPool F ordinal congruences pool fuel siteDepth kind s ↔
      ∃ sites ∈ placements congruences siteDepth,
        t ∈ Labels.fromPool F pool fuel (located (ordinal kind) sites) s := by
  constructor
  · intro h
    obtain ⟨r,mem,good,eq,entry,hit,kindOK,next,result⟩ := (Labels.mem_checkedTargets ..).mp h
    obtain ⟨sites,offered,tag⟩ := (observes_iff ..).mp kindOK
    exact ⟨sites,offered,(Labels.mem_checkedTargets ..).mpr ⟨r,mem,good,eq,entry,hit,tag,next,result⟩⟩
  · rintro ⟨sites,offered,h⟩
    obtain ⟨r,mem,good,eq,entry,hit,tag,next,result⟩ := (Labels.mem_checkedTargets ..).mp h
    exact (Labels.mem_checkedTargets ..).mpr ⟨r,mem,good,eq,entry,hit,(observes_iff ..).mpr ⟨sites,offered,tag⟩,next,result⟩

/-- Run the requested primitive word by scanning each supplied redex once
per current class. A caller may supply useful equivalent representatives
directly; a failed bounded run alone does not settle impossibility. -/
def runWith (supply : Pattern → List Pattern) (fuel siteDepth : Nat) : List Kind → Pattern → List Pattern
  | [], s => [F.canon s]
  | kind :: rest, s =>
    ((fromPool F ordinal congruences (supply s) fuel siteDepth kind s).flatMap
      (runWith supply fuel siteDepth rest)).eraseDups

/-- The direct witness traversal computes precisely the same class
membership as expanding all admissible label words at the same budget. -/
theorem fair_run_iff (k : Nat) (word : List Kind) (s t : Pattern) :
    t ∈ runWith F ordinal congruences (fun _ => Labels.pool k) k k word s ↔
      t ∈ search F ordinal congruences k word s := by
  induction word generalizing s t with
  | nil => simp [runWith,search,expand,Labels.runAt]
  | cons kind rest ih =>
    constructor
    · intro mem
      obtain ⟨u,first,tail⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp mem)
      obtain ⟨sites,allowed,hit⟩ := (fromPool_iff ..).mp first
      obtain ⟨labels,offered,after⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp ((ih u t).mp tail))
      refine List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨located (ordinal kind) sites :: labels,?_,?_⟩)
      · exact List.mem_flatMap.mpr ⟨sites,allowed,List.mem_map_of_mem offered⟩
      · exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨u,hit,after⟩)
    · intro mem
      obtain ⟨labels,offered,path⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp mem)
      obtain ⟨sites,allowed,tail,eligible,rfl⟩ :=
        List.mem_flatMap.mp offered |>.imp fun _ => And.imp_right List.mem_map.mp
      obtain ⟨u,first,after⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp path)
      exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨u,(fromPool_iff ..).mpr ⟨sites,allowed,first⟩,
        (ih u t).mpr (List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨tail,eligible,after⟩))⟩)

def fair (k : Nat) := runWith F ordinal congruences (fun _ => Labels.pool k) k k

theorem fair_exact (states : ∀ {x}, F.domain x = true → IsState x) (reference : reading.rules = .reference)
    (agreement : Labels.Agrees F)
    (plain : Label) (plain_is : F.label plain = .any) (word : List Kind) {s z : Pattern} (good : F.domain s = true) :
    (∃ k, z ∈ fair F ordinal congruences k word s) ↔
      ∃ t, Profile.Path (Step (L := L) (reading := reading) ordinal congruences) word s t ∧ F.canon t = z := by
  refine (exists_congr fun k => fair_run_iff F ordinal congruences k word s z).trans ?_
  exact search_exact F ordinal congruences states reference agreement plain plain_is word good

theorem provided_sound (states : ∀ {x}, F.domain x = true → IsState x) (reference : reading.rules = .reference)
    (agreement : Labels.Agrees F)
    (supply : Pattern → List Pattern) (fuel sites : Nat) (word : List Kind) {s z : Pattern} (good : F.domain s = true)
    (found : z ∈ runWith F ordinal congruences supply fuel sites word s) :
    ∃ t, Profile.Path (Step (L := L) (reading := reading) ordinal congruences) word s t ∧ F.canon t = z := by
  induction word generalizing s z with
  | nil => exact ⟨s,.nil _,(List.mem_singleton.mp found).symm⟩
  | cons kind word ih =>
    obtain ⟨u,hit,tail⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp found)
    obtain ⟨site,offered,hit⟩ := (fromPool_iff ..).mp hit
    obtain ⟨ok,edge⟩ := Labels.sound F states reference agreement good hit
    obtain ⟨t,path,last⟩ := ih ok tail
    exact ⟨t,.cons ⟨_,⟨site,((mem_placements ..).mp offered).1,rfl⟩,edge⟩ path,last⟩

/-- Erasing the primitive/site observations keeps precisely one plain
reaction for each letter in this run. -/
theorem erase_word (plain : Label) (plain_is : F.label plain = .any) {word : List Kind} {s t : Pattern}
    (path : Profile.Path (Step (L := L) (reading := reading) ordinal congruences) word s t) :
    Profile.Path (fun a l b => (referenceStructure RelationEnv.empty L reading).step a (F.label l) b)
      (List.replicate word.length plain) s t := by
  induction path with
  | nil => exact .nil _
  | @cons kind rest s u t edge tail ih =>
    obtain ⟨label,_,ss,ts,redex,contractum,w,position,rs,valid,us,after,_⟩ := edge
    have eq : ObjectEquivalent RelationEnv.empty L reading s redex := by
      cases label <;> exact position
    simp only [List.length_cons,List.replicate_succ]
    exact .cons (by rw [plain_is]; exact ⟨ss,ts,redex,contractum,w,eq,rs,valid,us,after,rfl⟩) ih

/-- A finite complete plain frontier supplies definitive negatives for
labelled goals outside it. Unresolved goals inside it remain pending. -/
def query (plain : Label) (supply : Pattern → List Pattern) (fuel sites : Nat) (word : List Kind)
    (s target : Pattern) : Option Bool :=
  if F.canon target ∈ runWith F ordinal congruences supply fuel sites word s then some true
  else if F.canon target ∈ F.run (List.replicate word.length plain) s then none else some false

theorem query_exact_when_answered (states : ∀ {x}, F.domain x = true → IsState x)
    (reference : reading.rules = .reference)
    (agreement : Labels.Agrees F) (plain : Label) (plain_is : F.label plain = .any)
    (supply : Pattern → List Pattern) (fuel sites : Nat) (word : List Kind)
    {s target : Pattern} (good : F.domain s = true) {answer : Bool}
    (answered : query F ordinal congruences plain supply fuel sites word s target = some answer) :
    answer = true ↔ ∃ t, Profile.Path (Step (L := L) (reading := reading) ordinal congruences) word s t ∧
      F.canon t = F.canon target := by
  unfold query at answered
  split at answered
  · rename_i checked
    obtain rfl := Option.some.inj answered
    exact ⟨fun _ => provided_sound F ordinal congruences states reference agreement supply fuel sites word good checked,
      fun _ => rfl⟩
  · split at answered
    · contradiction
    · rename_i excluded
      obtain rfl := Option.some.inj answered
      exact ⟨by simp,fun ⟨t,path,eq⟩ => (excluded ((F.run_exact _ good).mpr
        ⟨t,erase_word F ordinal congruences plain plain_is path,eq⟩)).elim⟩

/-- Adding candidate representatives preserves every positive answer. -/
theorem runWith_mono {small large : Pattern → List Pattern} (sub : ∀ s, small s ⊆ large s)
    (fuel sites : Nat) (word : List Kind) (s : Pattern) :
    runWith F ordinal congruences small fuel sites word s ⊆ runWith F ordinal congruences large fuel sites word s := by
  induction word generalizing s with
  | nil => exact fun _ mem => mem
  | cons kind word ih =>
    intro z hit
    obtain ⟨u,offered,rest⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hit)
    obtain ⟨r,rIn,ok,same,e,listed,tag,typed,canon⟩ := (Labels.mem_checkedTargets ..).mp offered
    refine List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨u,?_,ih _ rest⟩)
    exact (Labels.mem_checkedTargets ..).mpr ⟨r,sub _ rIn,ok,same,e,listed,tag,typed,canon⟩

/-- Start with the caller's useful equivalent presentations. The complete
numbering of finite syntax also covers representatives the seeds omit. -/
def seeded (seeds : Pattern → List Pattern) (k : Nat) :=
  runWith F ordinal congruences (fun s => seeds s ++ Labels.pool k) k k

theorem seeded_exact (states : ∀ {x}, F.domain x = true → IsState x) (reference : reading.rules = .reference)
    (agreement : Labels.Agrees F)
    (plain : Label) (plain_is : F.label plain = .any) (seeds : Pattern → List Pattern) (word : List Kind)
    {s z : Pattern} (good : F.domain s = true) :
    (∃ k, z ∈ seeded F ordinal congruences seeds k word s) ↔
      ∃ t, Profile.Path (Step (L := L) (reading := reading) ordinal congruences) word s t ∧ F.canon t = z := by
  constructor
  · rintro ⟨k,hit⟩
    exact provided_sound F ordinal congruences states reference agreement _ k k word good hit
  · intro path
    obtain ⟨k,hit⟩ := (fair_exact F ordinal congruences states reference agreement plain plain_is word good).mpr path
    exact ⟨k,runWith_mono F ordinal congruences (small := fun _ => Labels.pool k)
      (large := fun x => seeds x ++ Labels.pool k) (fun x => List.subset_append_right _ _) k k word s hit⟩

def nuCongruences := [3,4,5]
def commCongruences := [5,6,7]

abbrev searchNu := seeded Nu.profile Mobility.ordinal nuCongruences
  (fun s => s :: AmbientNuForms.presentations (Nu.profile.canon s))
abbrev searchComm := seeded Communicating.profile MobileComm.ordinal commCongruences
  (fun s => s :: AmbientCommForms.presentations (Communicating.profile.canon s))

theorem nu_exact (word : List Mobility) {s z : Pattern} (good : Nu.profile.domain s = true) :
    (∃ k, z ∈ searchNu k word s) ↔
      ∃ t, Profile.Path (Step (L := Mettapedia.Languages.ProcessCalculi.Ambient.Full.ambientNuCalc)
        (reading := AmbientNuForms.reading) Mobility.ordinal nuCongruences) word s t ∧ Nu.profile.canon t = z := by
  apply seeded_exact Nu.profile Mobility.ordinal nuCongruences _ rfl Labels.nu_agrees () rfl _ word good
  intro x gx
  exact ⟨by simpa using (AmbientNuForms.typed_of_domain gx).1.isWellScopedAt,
    (AmbientNuForms.typed_of_domain gx).2⟩

theorem comm_exact (word : List MobileComm) {s z : Pattern} (good : Communicating.profile.domain s = true) :
    (∃ k, z ∈ searchComm k word s) ↔
      ∃ t, Profile.Path (Step (L := Mettapedia.Languages.ProcessCalculi.Ambient.Comm.ambientCommCalc)
        (reading := AmbientCommForms.reading) MobileComm.ordinal commCongruences) word s t ∧
        Communicating.profile.canon t = z :=
  seeded_exact Communicating.profile MobileComm.ordinal commCongruences AmbientContextLabels.isState_of_process
    rfl Labels.comm_agrees .react rfl _ word good

end Mettapedia.GSLT.Compilation.AmbientQuotientSearch.Reactions
