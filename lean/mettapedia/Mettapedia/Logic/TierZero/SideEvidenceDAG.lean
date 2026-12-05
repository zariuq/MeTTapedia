import Mettapedia.Logic.TierZero.Kernel
import Mettapedia.Languages.Megalodon.KernelReachabilityAndPrims

/-! A computed side premise can instead cite an earlier, independently checked
evidence DAG. Evidence and proof occurrences have separate address spaces.
The authored premise list interleaves them; both address lists preserve the
order and multiplicity of their own occurrences. Auxiliary rows have no
imported hypotheses. Guest addresses therefore survive expansion and erasure. -/

namespace Mettapedia.Logic.TierZero.SideEvidenceDAG

universe u

structure Guest (G : Type u) where
  J : Type u
  R : Type u
  A : Type u
  describe : R → A → Option (List (Sum G J) × J)
  decideGuard : G → Bool

variable {G : Type u} (S : Guest G)

def guards {J : Type u} (ps : List (Sum G J)) : List G :=
  ps.filterMap (fun | .inl g => some g | .inr _ => none)

def ordinary {J : Type u} (ps : List (Sum G J)) : List J :=
  ps.filterMap (fun | .inl _ => none | .inr j => some j)

def computedInst (r : S.R) (a : S.A) : Option (List S.J × S.J) := do
  let (ps,c) ← S.describe r a
  if (guards ps).all S.decideGuard then some (ordinary ps,c) else none

abbrev computed : Presentation where
  J := S.J
  R := S.R
  A := S.A
  side _ := false
  inst := computedInst S

/-- Every cited evidence address must resolve in the checked prefix to the
entire expected claim, including its scope. -/
def citations [DecidableEq G] (bank : List G) : List G → List Nat → Bool
  | [], [] => true
  | g :: gs, i :: is => decide (bank[i]? = some g) && citations bank gs is
  | _, _ => false

def explicitInst [DecidableEq G] (bank : List G) (r : S.R) (a : S.A × List Nat) :
    Option (List S.J × S.J) := do
  let (ps,c) ← S.describe r a.1
  if citations bank (guards ps) a.2 then some (ordinary ps,c) else none

abbrev explicit [DecidableEq G] (bank : List G) : Presentation where
  J := S.J
  R := S.R
  A := S.A × List Nat
  side _ := false
  inst := explicitInst S bank

abbrev CompactRow := S.R × S.A × List Kid
abbrev ExplicitRow := S.R × (S.A × List Nat) × List Kid

def erase (n : ExplicitRow S) : CompactRow S := (n.1,n.2.1.1,n.2.2)

def demands (n : CompactRow S) : List G :=
  ((S.describe n.1 n.2.1).map (fun pc => guards pc.1)).getD []

/-- Equal side goals choose the same evidence occurrence, including when a
guest row or a premise is cited more than once. Missing rows yield a dangling
index and are refused by the receiving checker. -/
def expand [DecidableEq G] (bank : List G) (n : CompactRow S) : ExplicitRow S :=
  (n.1,(n.2.1,(demands S n).map bank.idxOf),n.2.2)

theorem erase_expand [DecidableEq G] (bank : List G) (rows : List (CompactRow S)) :
    (rows.map (expand S bank)).map (erase S) = rows := by
  induction rows with
  | nil => rfl
  | cons n ns ih => cases n with | mk r pair => cases pair; simp [erase, expand, ih]

variable [DecidableEq G] [DecidableEq S.J]

private theorem citations_sound {bank gs : List G} {is : List Nat}
    (ok : citations bank gs is = true) : ∀ g ∈ gs, g ∈ bank := by
  induction gs generalizing is with
  | nil => simp
  | cons g gs ih =>
    cases is with
    | nil => simp [citations] at ok
    | cons i is =>
      obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      exact fun q member => (List.mem_cons.mp member).elim
        (fun e => e ▸ List.mem_of_getElem? (of_decide_eq_true found)) (ih rest q)

private theorem canonical_refs (bank gs : List G) :
    citations bank gs (gs.map bank.idxOf) = true ↔ ∀ g ∈ gs, g ∈ bank := by
  refine ⟨citations_sound, ?_⟩
  induction gs with
  | nil => exact fun _ => rfl
  | cons g gs ih =>
    intro h
    have hg := List.getElem?_idxOf (h g (.head _))
    simpa [citations, hg] using ih (fun q hq => h q (.tail _ hq))

private theorem discharge_same (bank : List G) (look : Kid → Option S.J)
    (ps : List S.J) (ks : List Kid) :
    discharge (P := explicit S bank) look ps ks = discharge (P := computed S) look ps ks := by
  induction ps generalizing ks with
  | nil => cases ks <;> rfl
  | cons p ps ih => cases ks <;> simp [discharge, explicit, computed, ih]

omit [DecidableEq S.J] in
private theorem erase_inst (bank : List G) (valid : ∀ g ∈ bank, S.decideGuard g = true)
    (r : S.R) (a : S.A × List Nat) {out : List S.J × S.J}
    (h : explicitInst S bank r a = some out) :
    computedInst S r a.1 = some out := by
  cases hd : S.describe r a.1 with
  | none => simp [explicitInst, hd] at h
  | some pc =>
    by_cases hrefs : citations bank (guards pc.1) a.2 = true
    · have good := List.all_eq_true.mpr (fun x mem => valid x (citations_sound hrefs x mem))
      simpa [explicitInst,computedInst,hd,hrefs,good,-List.all_eq_true] using h
    · simp [explicitInst,hd,hrefs] at h

theorem erase_run (bank : List G) (valid : ∀ g ∈ bank, S.decideGuard g = true)
    (hyps done : List S.J) (rows : List (ExplicitRow S)) (out : List S.J)
    (ok : run (P := explicit S bank) hyps done rows = some out) :
    run (P := computed S) hyps done (rows.map (erase S)) = some out := by
  induction rows generalizing done with
  | nil => exact ok
  | cons n ns ih =>
    obtain ⟨r,a,ks⟩ := n
    cases hi : explicitInst S bank r a with
    | none => simp [run,hi] at ok
    | some pc =>
      obtain ⟨ps,c⟩ := pc
      have converted := erase_inst S bank valid r a hi
      simp only [run,hi] at ok
      split at ok
      next good =>
        have hc : discharge (P := computed S) (lookup hyps done) ps ks = true :=
          (discharge_same S bank (lookup (P := computed S) hyps done) ps ks).symm.trans good
        simpa [run,erase,converted,hc] using ih _ ok
      next => contradiction

def Covers (bank : List G) (rows : List (CompactRow S)) : Prop :=
  ∀ n ∈ rows, ∀ g ∈ demands S n, S.decideGuard g = true → g ∈ bank

theorem expand_run (bank : List G) (valid : ∀ g ∈ bank, S.decideGuard g = true)
    (hyps done : List S.J) (rows : List (CompactRow S)) (cover : Covers S bank rows) :
    run (P := explicit S bank) hyps done (rows.map (expand S bank)) =
    run (P := computed S) hyps done rows := by
  induction rows generalizing done with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨r,a,ks⟩ := n
    have tail : Covers S bank ns := fun m hm => cover m (.tail _ hm)
    cases hi : S.describe r a with
    | none => simp [expand,run,computed,explicit,computedInst,explicitInst,hi]
    | some pc =>
      have mem (g) (hg : g ∈ guards pc.1) (ok : S.decideGuard g = true) : g ∈ bank :=
        cover (r,a,ks) (.head _) g (by simpa [demands,hi] using hg) ok
      have same : citations bank (guards pc.1) ((guards pc.1).map bank.idxOf) =
          (guards pc.1).all S.decideGuard := by
        apply Bool.eq_iff_iff.mpr
        rw [canonical_refs, List.all_eq_true]
        exact ⟨fun h g hg => valid _ (h g hg), fun h g hg => mem _ hg (h g hg)⟩
      cases hcond : (guards pc.1).all S.decideGuard <;>
        simp [expand,demands,run,computed,explicit,computedInst,explicitInst,hi,same,hcond,ih _ tail,-List.all_eq_true]
      exact congrArg (fun b : Bool => if b then run (P := computed S) hyps (done ++ [pc.2]) ns else none)
        (discharge_same S bank (lookup (P := computed S) hyps done) _ _)

/-- The two sorts of occurrence references, in the order specified by the rule. -/
inductive Port
  | evidence (address : Nat)
  | proof (address : Kid)
  deriving DecidableEq, Repr

def interleave {J : Type u} : List (Sum G J) → List Nat → List Kid → Option (List Port)
  | [], [], [] => some []
  | .inl _ :: ps, i :: is, ks => (interleave ps is ks).map (.evidence i :: ·)
  | .inr _ :: ps, is, k :: ks => (interleave ps is ks).map (.proof k :: ·)
  | _, _, _ => none

def Port.proof? : Port → Option Kid
  | .evidence _ => none
  | .proof k => some k

def Port.evidence? : Port → Option Nat
  | .evidence i => some i
  | .proof _ => none

omit [DecidableEq G] in
theorem ordered_ports {J : Type u} {ps : List (Sum G J)} {is : List Nat} {ks : List Kid} {ports}
    (woven : interleave ps is ks = some ports) :
    ports.filterMap Port.evidence? = is ∧ ports.filterMap Port.proof? = ks := by
  induction ps generalizing is ks ports with
  | nil => cases is <;> cases ks <;> simp_all [interleave]
  | cons p ps ih =>
    cases p with
    | inl g =>
      cases is with
      | nil => simp [interleave] at woven
      | cons i is =>
        cases rest : interleave ps is ks with
        | none => simp [interleave,rest] at woven
        | some tail =>
          have h := ih rest
          simp [interleave,rest] at woven
          subst ports
          simp only [List.filterMap_cons,Port.proof?,Port.evidence?,h.1,h.2,and_self]
    | inr j =>
      cases ks with
      | nil => simp [interleave] at woven
      | cons k ks =>
        cases rest : interleave ps is ks with
        | none => simp [interleave,rest] at woven
        | some tail =>
          have h := ih rest
          simp [interleave,rest] at woven
          subst ports
          simp only [List.filterMap_cons,Port.proof?,Port.evidence?,h.1,h.2,and_self]

private theorem citations_length {bank gs : List G} {is : List Nat}
    (h : citations bank gs is = true) : gs.length = is.length := by
  induction gs generalizing is with
  | nil => cases is <;> simp_all [citations]
  | cons g gs ih =>
    cases is with
    | nil => simp [citations] at h
    | cons i is => exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp h).2)

private theorem ordinary_length (bank : List G) (look : Kid → Option S.J)
    {ps : List S.J} {ks : List Kid} (ok : discharge (P := explicit S bank) look ps ks = true) :
    ps.length = ks.length := by
  induction ps generalizing ks with
  | nil => cases ks <;> simp_all [discharge]
  | cons p ps ih =>
    cases ks with
    | nil => simp [discharge] at ok
    | cons k ks =>
      change (decide (look k = some p) && discharge (P := explicit S bank) look ps ks) = true at ok
      exact congrArg Nat.succ (ih (Bool.and_eq_true_iff.mp ok).2)

omit [DecidableEq G] in
private theorem weave_all {J : Type u} (ps : List (Sum G J)) (is : List Nat) (ks : List Kid)
    (hi : (guards ps).length = is.length) (hk : (ordinary ps).length = ks.length) :
    ∃ ports, interleave ps is ks = some ports := by
  induction ps generalizing is ks with
  | nil => cases is <;> cases ks <;> simp_all [guards,ordinary,interleave]
  | cons p ps ih =>
    cases p with
    | inl g =>
      cases is with
      | nil => simp [guards] at hi
      | cons i is =>
        obtain ⟨tail,ht⟩ := ih is ks (by simpa [guards] using hi) (by simpa [ordinary] using hk)
        exact ⟨.evidence i :: tail, by simp [interleave,ht]⟩
    | inr j =>
      cases ks with
      | nil => simp [ordinary] at hk
      | cons k ks =>
        obtain ⟨tail,ht⟩ := ih is ks (by simpa [guards] using hi) (by simpa [ordinary] using hk)
        exact ⟨.proof k :: tail, by simp [interleave,ht]⟩

/-- A successful guest step determines an ordered layout of *all* its side
and ordinary ports, with the same earlier guest addresses and no deleted
or duplicated positions. -/
theorem layout_of_accepted_row {bank : List G} {hyps done out : List S.J} {r : S.R} {a : S.A}
    {es : List Nat} {ks : List Kid}
    (ran : run (P := explicit S bank) hyps done [(r,(a,es),ks)] = some out) :
    ∃ ps j ports, S.describe r a = some (ps,j) ∧ out = done ++ [j] ∧
      interleave ps es ks = some ports ∧ ports.filterMap Port.evidence? = es ∧
      ports.filterMap Port.proof? = ks := by
  cases hd : S.describe r a with
  | none => simp [run,explicit,explicitInst,hd] at ran
  | some pc =>
    obtain ⟨ps,j⟩ := pc
    by_cases marks : citations bank (guards ps) es = true
    · have step : explicitInst S bank r (a,es) = some (ordinary ps,j) := by
        simp [explicitInst,hd,marks]
      simp only [run,step] at ran
      split at ran
      next ok =>
        have len := ordinary_length S bank (lookup (P := explicit S bank) hyps done) ok
        obtain ⟨ports,w⟩ := weave_all ps es ks (citations_length marks) len
        exact ⟨ps,j,ports,rfl,(Option.some.inj ran).symm,w,ordered_ports w⟩
      next => contradiction
    · simp [run,explicit,explicitInst,hd,marks] at ran

private def visible {J : Type u} (select : G → Bool) : Sum G J → Bool
  | .inl g => select g
  | .inr _ => true

/-- Physical layout with the evidence nodes as a prefix. A malformed evidence
reference cannot alias a guest node in the following block. -/
def Port.lower (prefixLength : Nat) : Port → Option Kid
  | .evidence i => if i < prefixLength then some (.node i) else none
  | .proof (.node j) => some (.node (prefixLength + j))
  | .proof (.hyp i) => some (.hyp i)

def Port.recover (prefixLength : Nat) : Kid → Port
  | .node i => if i < prefixLength then .evidence i else .proof (.node (i-prefixLength))
  | .hyp i => .proof (.hyp i)

theorem port_roundTrip (prefixLength : Nat) {port addr}
    (ok : Port.lower prefixLength port = some addr) : Port.recover prefixLength addr = port := by
  cases port with
  | evidence i =>
    by_cases h : i < prefixLength
    · simp [Port.lower,h] at ok
      cases ok
      simp [Port.recover,h]
    · simp [Port.lower,h] at ok
  | proof ref =>
    cases ref <;> simp [Port.lower] at ok <;> cases ok <;> simp [Port.recover]

/-- A fixed channel policy selects which side premises are visible as edges.
Choosing a predicate of a side goal's static space gives one exclusive source
of evidence per space. Ordinary premise occurrences always remain. -/
abbrev selective (expose : G → Bool) : Guest G := { S with
  describe := fun r a => do
    let (ps,c) ← S.describe r a
    if (guards ps).all (fun g => expose g || S.decideGuard g) then
      some (ps.filter (visible expose),c)
    else none }

omit [DecidableEq G] in
private theorem filter_split {J : Type u} (ps : List (Sum G J)) (showG : G → Bool) :
    let filtered := ps.filter (visible showG)
    guards filtered = (guards ps).filter showG ∧ ordinary filtered = ordinary ps := by
  induction ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    dsimp only at ih ⊢
    cases p with
    | inl g => cases h : showG g <;> simpa [guards,ordinary,List.filter_cons,visible,h] using ih
    | inr j => simpa [guards,ordinary,List.filter_cons,visible] using ih

omit [DecidableEq G] in
private theorem split_validity (gs : List G) (use ok : G → Bool) :
    (gs.all (fun g => use g || ok g) && (gs.filter use).all ok) = gs.all ok := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases hu : use g <;> cases ho : ok g <;>
      simp [hu,ho,ih,-List.all_filter]

omit [DecidableEq G] [DecidableEq S.J] in
theorem selected_instance (use : G → Bool) (r : S.R) (a : S.A) :
    computedInst (selective S use) r a = computedInst S r a := by
  cases h : S.describe r a with
  | none => simp [computedInst,selective,h]
  | some pc =>
    obtain ⟨fg,fo⟩ := filter_split pc.1 use
    have both := split_validity (guards pc.1) use S.decideGuard
    cases outer : (guards pc.1).all (fun g => use g || S.decideGuard g) with
    | false =>
      simp only [outer,Bool.false_and] at both
      simp [computedInst,selective,h,outer,← both,-List.all_eq_true,-List.all_filter]
    | true =>
      simp only [outer,Bool.true_and] at both
      simp [computedInst,selective,h,outer,-List.all_eq_true,-List.all_filter]
      rw [fg,fo,both]

omit [DecidableEq G] [DecidableEq S.J] in
theorem selected_presentation (use : G → Bool) : computed (selective S use) = computed S := by
  exact congrArg (fun (i : S.R → S.A → Option (List S.J × S.J)) =>
    (⟨S.J,S.R,S.A,i,fun _ => false⟩ : Presentation)) (funext fun r => funext (selected_instance S use r))

section Sealed
variable (E : Presentation.{u}) (V : Guest E.J) [DecidableEq E.J] [DecidableEq V.J]

/-- Auxiliary roots cannot cite guest hypotheses: even unreferenced evidence
rows are validated from the empty hypothesis list. -/
def checkExplicit (library : List V.J) (evidence : List (Node E)) (rows : List (ExplicitRow V))
    (root : Kid) (goal : V.J) : Bool :=
  match run (P := E) [] [] evidence with
  | none => false
  | some bank => check (P := explicit V bank) library rows root goal

omit [DecidableEq V.J] in
private theorem bank_sound (meaning : ∀ g, Derivable E [] g → V.decideGuard g = true)
    (evidence : List (Node E)) (bank : List E.J) (ok : run (P := E) [] [] evidence = some bank) :
    ∀ g ∈ bank, V.decideGuard g = true :=
  fun g mem => meaning g (run_sound [] evidence bank (by simp) ok g mem)

/-- Arbitrary accepted submissions erase to the same guest proof. A bad or
misrouted witness may be lost by erasure, so reflection is stated on accepted
explicit submissions. -/
theorem reflect_accepted (meaning : ∀ g, Derivable E [] g → V.decideGuard g = true)
    {library : List V.J} {evidence : List (Node E)} {rows : List (ExplicitRow V)} {root goal}
    (ok : checkExplicit E V library evidence rows root goal = true) :
    check (P := computed V) library (rows.map (erase V)) root goal = true := by
  cases hbank : run (P := E) [] [] evidence with
  | none => simp [checkExplicit,hbank] at ok
  | some bank =>
    cases hrun : run (P := explicit V bank) library [] rows with
    | none => simp [checkExplicit,hbank,check,hrun] at ok
    | some out =>
      have moved := erase_run V bank (bank_sound E V meaning evidence bank hbank) library [] rows out hrun
      have addr : lookup (P := computed V) library out root =
          lookup (P := explicit V bank) library out root := by cases root <;> rfl
      simp only [checkExplicit,hbank,check,hrun,decide_eq_true_eq] at ok
      simp only [check,moved,decide_eq_true_eq]
      exact addr.trans ok

theorem canonical_check (meaning : ∀ g, Derivable E [] g → V.decideGuard g = true)
    {evidence : List (Node E)} {bank : List E.J} (ok : run (P := E) [] [] evidence = some bank)
    (library : List V.J) (rows : List (CompactRow V)) (cover : Covers V bank rows) (root goal) :
    checkExplicit E V library evidence (rows.map (expand V bank)) root goal =
      check (P := computed V) library rows root goal := by
  have move := expand_run V bank (bank_sound E V meaning evidence bank ok) library [] rows cover
  simp only [checkExplicit,ok,check,move]
  cases run (P := computed V) library [] rows <;> rfl

omit [DecidableEq V.J] in
private theorem gather (prove : ∀ g, V.decideGuard g = true → Derivable E [] g) (gs : List E.J) :
    ∃ (evidence : List (Node E)) (bank : List E.J), run (P := E) [] [] evidence = some bank ∧
      ∀ g ∈ gs, V.decideGuard g = true → g ∈ bank := by
  induction gs with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons g gs ih =>
    obtain ⟨prev,bank,ran,covered⟩ := ih
    by_cases good : V.decideGuard g = true
    · obtain ⟨code,root,out,runCode,found⟩ := derivable_proves (prove g good)
      have mem : g ∈ out := by
        cases root with
        | hyp i => simp [lookup] at found
        | node i => exact List.mem_of_getElem? found
      refine ⟨prev ++ shiftProof bank.length code, bank ++ out, ?_, ?_⟩
      · rw [run_append,ran,Option.bind_some]
        simpa [runCode] using run_shift (P := E) [] bank [] code
      · intro x hx valid
        rcases List.mem_cons.mp hx with rfl | inTail
        · exact List.mem_append_right _ mem
        · exact List.mem_append_left _ (covered x inTail valid)
    · exact ⟨prev,bank,ran,fun x hx valid => (List.mem_cons.mp hx).elim
        (fun e => (good (e ▸ valid)).elim) (fun tail => covered x tail valid)⟩

/-- A single finite checked prefix suffices for every root, goal and receiving
guest library of this script. Only the finitely requested, true guards need proofs. -/
theorem finite_expansion (meaning : ∀ g, Derivable E [] g ↔ V.decideGuard g = true)
    (rows : List (CompactRow V)) :
    ∃ (evidence : List (Node E)) (bank : List E.J), run (P := E) [] [] evidence = some bank ∧
      ∀ library root goal, checkExplicit E V library evidence (rows.map (expand V bank)) root goal =
        check (P := computed V) library rows root goal := by
  obtain ⟨code,bank,ok,cover⟩ := gather E V (fun g => (meaning g).mpr) (rows.flatMap (demands V))
  exact ⟨code,bank,ok,fun lib root goal => canonical_check E V (fun g => (meaning g).mp) ok lib rows
    (fun n hn g hg => cover g (List.mem_flatMap.mpr ⟨n,hn,hg⟩)) root goal⟩
end Sealed

/-- Follow ordinary proof edges back to their imported slots. The set removes
duplicate support, while the parent lists retain both occurrences. -/
def readSupport (limit : Nat) (cache : Array (Finset Nat)) : Kid → Option (Finset Nat)
  | .hyp i => if i < limit then some {i} else none
  | .node i => cache[i]?

def importSupport (limit : Nat) (edges : List (List Kid)) (root : Kid) : Option (Finset Nat) := do
  let cache ← edges.foldlM (fun (done : Array (Finset Nat)) ps => do
    let used ← ps.mapM (readSupport limit done)
    return done.push (used.foldl (· ∪ ·) ∅)) #[]
  readSupport limit cache root

omit [DecidableEq S.J] in
theorem support_preserved (bank : List G) (rows : List (CompactRow S)) (limit : Nat) (root : Kid) :
    importSupport limit ((rows.map (expand S bank)).map (·.2.2)) root =
      importSupport limit (rows.map (·.2.2)) root := by
  simp [List.map_map,Function.comp_def,expand]

namespace Megalodon
open Mettapedia.Languages.Megalodon
open RuleModuleBindings RuleModuleLazyConv KernelReachabilityAndPrims

structure Goal where
  scope : Decls
  name : Name
  value : TermEntry
  deriving DecidableEq, Repr

def correct (g : Goal) := decide (dsTermFn g.scope g.name = g.value)

/-- The single declaration at the head determines whether the suffix may be
inspected. A matching parameter shadows every older definition of that name. -/
def headEntry (d : Decl) (n : Name) : Option TermEntry :=
  match d with
  | .param k a => if n=k then some (.param a) else none
  | .defn k a b | .real k a b => if n=k then some (.defn a b) else none
  | .axiom_ .. | .hole .. | .thm .. => none

private theorem lookup_cons (d : Decl) (ds : Decls) (n : Name) :
    dsTermFn (.cons d ds) n = (headEntry d n).getD (dsTermFn ds n) := by
  cases d <;> simp [headEntry,dsTermFn,apply_ite Option.getD]
  all_goals split <;> rfl

def instruction (g : Goal) : Option (List Goal × Goal) :=
  match g.scope with
  | .nil => if g.value = .absent then some ([],g) else none
  | .cons d ds =>
    match headEntry d g.name with
    | some actual => if actual = g.value then some ([],g) else none
    | none => some ([{g with scope := ds}],g)

abbrev lookupTheory : Presentation where
  J := Goal
  R := Unit
  A := Goal
  side _ := false
  inst _ := instruction

/-- Independent adequacy for explicit lookup evidence. Inference reads one
declaration. The computational reference searches the whole declaration list. -/
theorem lookup_adequacy (g : Goal) : Derivable lookupTheory [] g ↔ correct g = true := by
  constructor
  · intro proof
    refine Derivable.rec (P := lookupTheory) (hyps := [])
      (motive := fun q _ => correct q = true) (fun mem => by simp at mem) ?_ proof
    intro r a ps c inst _ ih
    change instruction a = some (ps,c) at inst
    obtain ⟨ds,n,v⟩ := a
    cases ds with
    | nil =>
      by_cases eq : v = .absent
      · simp [instruction,eq] at inst
        obtain ⟨rfl,rfl⟩ := inst
        simp [correct,dsTermFn]
      · simp [instruction,eq] at inst
    | cons d rest =>
      cases h : headEntry d n with
      | some e =>
        by_cases eq : e=v
        · simp [instruction,h,eq] at inst
          obtain ⟨rfl,rfl⟩ := inst
          simp [correct,lookup_cons,h,eq]
        · simp [instruction,h,eq] at inst
      | none =>
        simp [instruction,h] at inst
        obtain ⟨rfl,rfl⟩ := inst
        have seen := ih ⟨rest,n,v⟩ (by simp) rfl
        simpa [correct,lookup_cons,h] using seen
  · obtain ⟨ds,n,v⟩ := g
    induction ds with
    | nil =>
      intro ok
      have eq : v = .absent := (of_decide_eq_true ok : dsTermFn .nil n = v).symm
      exact .rule (P := lookupTheory) (hyps := []) (r := ()) (a := ⟨.nil,n,v⟩) (ps := [])
        (by simp [lookupTheory,instruction,eq]) (by simp)
    | cons d rest ih =>
      intro ok
      have he := (of_decide_eq_true ok : dsTermFn (.cons d rest) n = v)
      rw [lookup_cons] at he
      cases h : headEntry d n with
      | some e =>
        have same : e=v := by simpa [h] using he
        exact .rule (P := lookupTheory) (hyps := []) (r := ()) (a := ⟨.cons d rest,n,v⟩) (ps := [])
          (by simp [lookupTheory,instruction,h,same]) (by simp)
      | none =>
        apply Derivable.rule (P := lookupTheory) (hyps := []) (r := ()) (a := ⟨.cons d rest,n,v⟩) (ps := [⟨rest,n,v⟩])
        · simp [lookupTheory,instruction,h]
        · intro p hp _
          have eq : p = ⟨rest,n,v⟩ := List.mem_singleton.mp hp
          subst p
          exact ih (by simpa [correct,h] using he)

inductive Claim
  | permit (id : Nat)
  | resolved (name : Name) (entry : TermEntry)
  | pair (left right : Claim)
  deriving DecidableEq, Repr

inductive Rule
  | read (first last : Nat) (name : Name) (entry : TermEntry)
  | pair (left right : Claim)
  deriving DecidableEq, Repr

/-- A receiving library authorizes a named lookup by two ordinary premises.
The middle premise can be computed privately or discharged by a checked
lookup row. A natural-number argument identifies the source occurrence. -/
abbrev guest (scope : Decls) : Guest Goal where
  J := Claim
  R := Rule
  A := Nat
  decideGuard := correct
  describe r _ := match r with
    | .read p q n v => some ([.inr (.permit p), .inl ⟨scope,n,v⟩, .inr (.permit q)], .resolved n v)
    | .pair a b => some ([.inr a,.inr b],.pair a b)

theorem exchange (scope : Decls) (rows : List (CompactRow (guest scope))) :
    ∃ (evidence : List (Node lookupTheory)) (bank : List Goal),
      run (P := lookupTheory) [] [] evidence = some bank ∧ ∀ library root goal,
      checkExplicit lookupTheory (guest scope) library evidence (rows.map (expand (guest scope) bank)) root goal =
        check (P := computed (guest scope)) library rows root goal :=
  finite_expansion lookupTheory (guest scope) lookup_adequacy rows

/-- A concrete evidence compiler. The claimed entry in a request does not
choose its proof: starting at the newest declaration determines the actual
entry, and the receiving checker compares the claim to that entry. -/
structure Prefix where
  code : List (Node lookupTheory)
  bank : List Goal
  deriving DecidableEq

private abbrev actual (ds : Decls) (n : Name) : Goal := ⟨ds,n,dsTermFn ds n⟩

private def pushEvidence (p : Prefix) (g : Goal) (parents : List Kid) : Prefix :=
  ⟨p.code ++ [((),g,parents)], p.bank ++ [g]⟩

def ensureLookup (n : Name) (ds : Decls) (p : Prefix) : Prefix :=
  if actual ds n ∈ p.bank then p else
  match ds with
  | .nil => pushEvidence p (actual .nil n) []
  | .cons d rest =>
    match headEntry d n with
    | some _ => pushEvidence p (actual (.cons d rest) n) []
    | none =>
      let q := ensureLookup n rest p
      pushEvidence q (actual (.cons d rest) n) [.node (q.bank.idxOf (actual rest n))]

private def Valid (p : Prefix) := run (P := lookupTheory) [] [] p.code = some p.bank

private theorem push_valid {p : Prefix} (ok : Valid p) (g : Goal) (ps : List Goal) (kids : List Kid)
    (inst : instruction g = some (ps,g))
    (ports : discharge (P := lookupTheory) (lookup [] p.bank) ps kids = true) :
    Valid (pushEvidence p g kids) := by
  change run (P := lookupTheory) [] [] (p.code ++ [((),g,kids)]) = _
  rw [run_append (P := lookupTheory),show run (P := lookupTheory) [] [] p.code = some p.bank from ok,Option.bind_some]
  simp [run,inst,ports,pushEvidence]

private theorem ensure_valid (n : Name) (ds : Decls) (p : Prefix) (ok : Valid p) :
    Valid (ensureLookup n ds p) ∧ (∀ g ∈ p.bank, g ∈ (ensureLookup n ds p).bank) ∧
      actual ds n ∈ (ensureLookup n ds p).bank := by
  induction ds generalizing p with
  | nil =>
    by_cases mem : actual .nil n ∈ p.bank
    · simpa only [ensureLookup,ite_eq_left mem] using (show Valid p ∧ (∀ g ∈ p.bank, g ∈ p.bank) ∧
        actual .nil n ∈ p.bank from ⟨ok,fun _ h => h,mem⟩)
    · rw [ensureLookup,ite_eq_right mem]
      refine ⟨push_valid ok _ [] [] (by simp [instruction,dsTermFn]) rfl, ?_, ?_⟩
      · exact fun _ h => List.mem_append_left _ h
      · simp [pushEvidence]
  | cons d rest ih =>
    by_cases mem : actual (.cons d rest) n ∈ p.bank
    · rw [ensureLookup,ite_eq_left mem]
      exact ⟨ok,fun _ h => h,mem⟩
    · rw [ensureLookup,ite_eq_right mem]
      cases view : headEntry d n with
      | some e =>
        refine ⟨push_valid ok _ [] [] (by simp [instruction,actual,lookup_cons,view]) rfl,
          fun _ h => List.mem_append_left _ h, by simp [pushEvidence]⟩
      | none =>
        let q := ensureLookup n rest p
        obtain ⟨checked,grows,hasRoot⟩ := ih p ok
        refine ⟨push_valid checked _ [actual rest n] [.node (q.bank.idxOf (actual rest n))] ?_ ?_,
          fun g h => List.mem_append_left _ (grows g h), by simp [pushEvidence]⟩
        · simp [instruction,actual,lookup_cons,view]
        · change (decide (q.bank[q.bank.idxOf (actual rest n)]? = some (actual rest n)) && true) = true
          rw [Bool.and_true]
          exact decide_eq_true (List.getElem?_idxOf hasRoot)

def prepareAll : List Goal → Prefix → Prefix
  | [], p => p
  | g :: gs, p => prepareAll gs (ensureLookup g.name g.scope p)

private theorem prepare_valid (gs : List Goal) (p : Prefix) (ok : Valid p) :
    Valid (prepareAll gs p) ∧ (∀ g ∈ p.bank, g ∈ (prepareAll gs p).bank) ∧
      ∀ g ∈ gs, correct g = true → g ∈ (prepareAll gs p).bank := by
  induction gs generalizing p with
  | nil => exact ⟨ok,fun _ h => h,by simp⟩
  | cons g gs ih =>
    obtain ⟨safe,grows,root⟩ := ensure_valid g.name g.scope p ok
    obtain ⟨checked,extendsOld,contains⟩ := ih _ safe
    refine ⟨checked,fun k h => extendsOld k (grows k h), ?_⟩
    intro k hk yes
    rcases List.mem_cons.mp hk with rfl | inTail
    · have eq : actual k.scope k.name = k := by
        cases k with | mk scope name value =>
          have := (of_decide_eq_true yes : dsTermFn scope name = value)
          simp [actual,this]
      exact extendsOld _ (eq ▸ root)
    · exact contains _ inTail yes

def prepare (scope : Decls) (rows : List (CompactRow (guest scope))) : Prefix :=
  prepareAll (rows.flatMap (demands (guest scope))) ⟨[],[]⟩

theorem prepared_check (scope : Decls) (rows : List (CompactRow (guest scope))) (lib root goal) :
    let p := prepare scope rows
    checkExplicit lookupTheory (guest scope) lib p.code (rows.map (expand (guest scope) p.bank)) root goal =
      check (P := computed (guest scope)) lib rows root goal := by
  obtain ⟨ok,_,allGuards⟩ := prepare_valid (rows.flatMap (demands (guest scope))) ⟨[],[]⟩ rfl
  exact canonical_check lookupTheory (guest scope) (fun g => (lookup_adequacy g).mp) ok lib rows
    (fun n hn g hg => allGuards g (List.mem_flatMap.mpr ⟨n,hn,hg⟩)) root goal

namespace Controls
private abbrev key : Name := .nil
private abbrev newValue : TermEntry := .defn .prop (.prim .z)
private abbrev oldValue : TermEntry := .param .prop
private abbrev old : Decls := .cons (.param key .prop) .nil
private abbrev shadow : Decls := .cons (.real key .prop (.prim .z)) old
private abbrev scope : Decls := .cons (.axiom_ (.o key) (.prim .z)) shadow
private abbrev theory := guest scope
private abbrev lib : List Claim := [.permit 5,.permit 7,.permit 11]
private abbrev j : Claim := .resolved key newValue
private abbrev goal : Claim := .pair (.pair j j) j
private abbrev es : List (Node lookupTheory) :=
  [((),⟨shadow,key,newValue⟩,[]),((),⟨scope,key,newValue⟩,[.node 0])]
private abbrev bank : List Goal := [⟨shadow,key,newValue⟩,⟨scope,key,newValue⟩]
private abbrev rows : List (CompactRow theory) :=
  [(.read 5 7 key newValue,80,[.hyp 0,.hyp 1]),(.read 7 5 key newValue,81,[.hyp 1,.hyp 0]),
   (.pair j j,82,[.node 0,.node 0]),(.pair (.pair j j) j,83,[.node 2,.node 1])]

/-- One lookup chain is shared by the first two guest rules. The parent
pair 0,0 is deliberately repeated. Slot 2 of the library remains unused. -/
theorem shared_ordered :
    run (P := lookupTheory) [] [] es = some bank ∧
    check (P := computed theory) lib rows (.node 3) goal = true ∧
    checkExplicit lookupTheory theory lib es (rows.map (expand theory bank)) (.node 3) goal = true ∧
    (rows.map (expand theory bank)).map (fun n => (n.2.1,n.2.2)) =
      [((80,[1]),[.hyp 0,.hyp 1]),((81,[1]),[.hyp 1,.hyp 0]),
       ((82,[]),[.node 0,.node 0]),((83,[]),[.node 2,.node 1])] ∧
    importSupport lib.length (rows.map (·.2.2)) (.node 3) = some {0,1} := by decide

theorem shared_generated_prefix : prepare scope rows = ⟨es,bank⟩ := by decide

private abbrev readNew : Rule := .read 5 7 key newValue
private abbrev readOld : Rule := .read 5 7 key oldValue
private abbrev badScope : ExplicitRow theory := (readNew,(80,[0]),[.hyp 0,.hyp 1])

/-- The suffix has the same returned entry but a different scope. Erasure
discards the forged edge, so accepting its erasure cannot license this
particular submitted graph. Reordering two distinct permissions also fails. -/
theorem wrong_evidence_or_parent :
    checkExplicit lookupTheory theory lib es [badScope] (.node 0) j = false ∧
    check (P := computed theory) lib [erase theory badScope] (.node 0) j = true ∧
    checkExplicit lookupTheory theory lib es [(readNew,(80,[1]),[.hyp 1,.hyp 0])] (.node 0) j = false ∧
    checkExplicit lookupTheory theory lib es [(readNew,(80,[1]),[.hyp 0,.hyp 0])] (.node 0) j = false ∧
    checkExplicit lookupTheory theory lib es [(readNew,(80,[2]),[.hyp 0,.hyp 1])] (.node 0) j = false := by decide

/-- An older declaration cannot supply a shadowed name. A forged support
edge in a disconnected evidence row invalidates the entire submitted bank. -/
theorem wrong_value_or_authority :
    check (P := computed theory) lib [(readOld,0,[.hyp 0,.hyp 1])] (.node 0) (.resolved key oldValue) = false ∧
    checkExplicit lookupTheory theory lib [((),⟨shadow,key,oldValue⟩,[])]
      [(readOld,(0,[0]),[.hyp 0,.hyp 1])] (.node 0) (.resolved key oldValue) = false ∧
    checkExplicit lookupTheory theory lib (es ++ [((),⟨scope,key,newValue⟩,[.hyp 0])])
      (rows.map (expand theory bank)) (.node 3) goal = false := by decide
private abbrev twoLookups : Guest Goal where
  J := Unit
  R := Unit
  A := TermEntry
  decideGuard := correct
  describe _ claimed := some ([.inl ⟨scope,key,newValue⟩, .inl ⟨scope,.o key,claimed⟩],())

private abbrev byName := selective twoLookups (fun g => decide (g.name = key))

/-- One authored instance mixes an explicit lookup and a private computation.
The explicit address cannot be duplicated to bypass the private check. -/
theorem mixed_channels :
    checkExplicit lookupTheory byName [] es [((),(.absent,[1]),[])] (.node 0) () = true ∧
    checkExplicit lookupTheory byName [] es [((),(.absent,[1,1]),[])] (.node 0) () = false ∧
    checkExplicit lookupTheory byName [] es [((),(oldValue,[1]),[])] (.node 0) () = false ∧
    interleave ([.inr (Claim.permit 5), .inl (⟨scope,key,newValue⟩ : Goal), .inr (.permit 7)])
      [1] [.hyp 0,.hyp 1] = some [.proof (.hyp 0),.evidence 1,.proof (.hyp 1)] := by decide
end Controls
end Megalodon
end Mettapedia.Logic.TierZero.SideEvidenceDAG
