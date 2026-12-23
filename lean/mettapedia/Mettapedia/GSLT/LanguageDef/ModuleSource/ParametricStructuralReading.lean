module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

/-!
# Reading a page in the kernel

`ParametricDeclarations.read` recurs through the nested premises of an inference and compares the
declarations that share a name. Neither computation is available to Lean's kernel once it is imported.
`readNamed` computes the same signature by structural recursion, for a page on which no two inferences
have the same name. By `read_of_named` the loader reads what it reads, so a theorem can state by
reflexivity which operations, judgments and inferences a file contains.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations
open ParametricDecode (Context Family Declarations Judgment Hypothesis Rule heads)
open ParametricImports (link vocabulary labels checkNames)
open Parametric
open LbnfDecode (Decode)
variable {A B : Type}

mutual
def hypothesisR (f : A → Decode B) : Hypothesis A → Decode (Hypothesis B)
  | .call fact => return .call fact
  | .absent x t => return .absent x t
  | .each c x p => return .each c x (← hypothesisR f p)
  | .fresh x a body => return .fresh x (← f a) (← hypothesesR f body)
  | .assuming fact body => return .assuming fact (← hypothesesR f body)
  | .proving c bs ends l r => do
    let ends ← ends.mapM fun pair => do return (← f pair.1,← f pair.2)
    return .proving c (← bs.mapM f) ends l r
termination_by structural p => p

def hypothesesR (f : A → Decode B) : List (Hypothesis A) → Decode (List (Hypothesis B))
  | [] => return []
  | p :: ps => do return (← hypothesisR f p) :: (← hypothesesR f ps)
termination_by structural ps => ps
end

mutual
theorem hypothesis_eq (f : A → Decode B) : ∀ p, hypothesis f p = hypothesisR f p
  | .call _ | .absent .. => by simp only [hypothesis, hypothesisR]
  | .each c x p => by simp only [hypothesis, hypothesisR, hypothesis_eq f p]
  | .fresh x a body => by simp only [hypothesis, hypothesisR, hypotheses_eq f body]
  | .assuming fact body => by simp only [hypothesis, hypothesisR, hypotheses_eq f body]
  | .proving .. => by simp only [hypothesis, hypothesisR]
theorem hypotheses_eq (f : A → Decode B) : ∀ ps, ps.mapM (hypothesis f) = hypothesesR f ps
  | [] => by simp only [List.mapM_nil, hypothesesR]
  | p :: ps => by simp only [List.mapM_cons, hypothesesR, hypothesis_eq f p, hypotheses_eq f ps]
end

def ruleR (f : A → Decode B) (r : Rule A) : Decode (Rule B) := do
  let ctx ← r.context.mapM fun pair => do return (pair.1,← f pair.2)
  let instances ← r.instances.mapM fun x => do
    return ParametricDecode.InstanceAt.mk x.head x.occurrence (← x.arguments.mapM f)
  return ⟨r.label,ctx,← hypothesesR f r.hypotheses,r.goal,instances,r.bindings,r.remainders⟩

theorem rule_eq (f : A → Decode B) (r : Rule A) : rule f r = ruleR f r := by
  simp only [rule, ruleR, hypotheses_eq]

def extendR (base : Context) (b : Block) : Decode Context := do
  let fs := vocabulary [base] b.sorts
  if ok : (labels fs).Nodup then
    let H := heads fs
    let terms ← b.constructors.mapM (check H constructor)
    let forms ← b.judgments.mapM (check H judgment)
    let rules ← b.rules.mapM (check H ruleR)
    checkNames (link [base] b.sorts ok ⟨terms,forms,rules⟩)
  else
    throw "two declarations introduce the same sort"

theorem extend_eq (base : Context) (b : Block) : extend base b = extendR base b := by
  have same : ∀ H : Sorts, check H (F := Rule) (fun {A B} => rule (A := A) (B := B)) =
      check H (F := Rule) (fun {A B} => ruleR (A := A) (B := B)) := by
    intro H; funext s; simp only [check, rule_eq]
  simp only [extend, extendR, same]

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations
open ParametricDecode (Hypothesis Rule)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (Applications applicationDepths)
variable {S : Type}

mutual
def readPremiseR (φ : Applications) : Hypothesis S → Hypothesis S
  | .call c => .call (readCall φ c)
  | .fresh x a ps => .fresh x a (readPremisesR (φ.shadow x) ps)
  | .assuming h ps => .assuming (readCall φ h) (readPremisesR φ ps)
  | .proving c bs ends l r =>
    let read := interpret true (φ.under bs.length)
    .proving c bs ends (read l) (read r)
  | .absent x t => .absent x (interpret true φ t)
  | .each c x p => .each c x (readPremiseR (φ.shadow x) p)
termination_by structural p => p

def readPremisesR (φ : Applications) : List (Hypothesis S) → List (Hypothesis S)
  | [] => []
  | p :: ps => readPremiseR φ p :: readPremisesR φ ps
termination_by structural ps => ps
end

mutual
theorem readPremise_eq (φ : Applications) : ∀ p : Hypothesis S, readPremise φ p = readPremiseR φ p
  | .call _ | .absent .. | .proving .. => by simp only [readPremise, readPremiseR]
  | .each _ x p => by simp only [readPremise, readPremiseR, readPremise_eq (φ.shadow x) p]
  | .fresh x _ ps => by simp only [readPremise, readPremiseR, readPremises_eq (φ.shadow x) ps]
  | .assuming _ ps => by simp only [readPremise, readPremiseR, readPremises_eq φ ps]
theorem readPremises_eq (φ : Applications) : ∀ ps : List (Hypothesis S), ps.map (readPremise φ) = readPremisesR φ ps
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, readPremisesR, readPremise_eq φ p, readPremises_eq φ ps]
end

def readingR (slots : Slots) (s : Written Rule) : Written Rule :=
  let r := s.body
  let bodies := r.context.filterMap fun (x,t) =>
    match t with | .arrow .. => none | _ => some x
  let sides := match r.goal with
    | .rewriting l _ => [l]
    | .equation l r => [l,r]
    | .judgment _ => []
  let raw := sides.map (interpret false {slots})
  let φ : Applications := {bodies, slots, captured := fun x => (raw.flatMap (applicationDepths x)).min?.getD 0}
  let term := interpret true φ
  let claim := match r.goal with
    | .judgment j => ParametricDecode.Goal.judgment (readCall φ j)
    | .rewriting l r => .rewriting (term l) (term r)
    | .equation l r => .equation (term l) (term r)
  {s with body := {r with hypotheses := readPremisesR φ r.hypotheses,goal := claim}}

theorem reading_eq (slots : Slots) (s : Written Rule) : reading slots s = readingR slots s := by
  unfold reading readingR
  simp only [readPremises_eq]
  rfl

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricJoins

def Scope.readingR (s : Scope) : ParametricDeclarations.Block :=
  let slots := ParametricDeclarations.fieldCounts s.spelling
  {s.spelling with
    sorts := Vocabulary.complete s.spelling
    rules := s.rules.map fun row =>
      if row.origin.imported then row.body else ParametricDeclarations.readingR slots row.body}

theorem Scope.reading_eq (s : Scope) : s.reading = s.readingR := by
  simp only [Scope.reading, Scope.readingR, ParametricDeclarations.reading_eq]

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricJoins

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly
open ParametricJoins (Column RuleLabel RuleEntry assign issue append distinct identify join ruleLabel)
open ParametricDecode (Rule)
open ParametricDeclarations (Written)
open Parametric (Constructor)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

/-- Declarations with different names need no comparison. -/
def identifyNamed (s : ParametricJoins.Scope) : Decode ParametricJoins.Scope :=
  if (s.rules.map ruleLabel).Nodup then .ok s else .error "two declarations have the same name"

theorem distinct_of_nodup {s : ParametricJoins.Scope} (h : (s.rules.map ruleLabel).Nodup) : distinct s = s := by
  have kept : (s.rules.zipIdx.filter fun (x, i) => (s.rules.map ruleLabel).idxOf (ruleLabel x) == i) =
      s.rules.zipIdx := by
    refine List.filter_eq_self.mpr fun ⟨x, i⟩ mem => ?_
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mem)
    have first := List.Nodup.idxOf_getElem h i (by simpa using inside)
    rw [List.getElem_map, same] at first
    simpa using first
  simp only [distinct]
  rw [kept, List.zipIdx_map_fst]

theorem identify_of_nodup {s : ParametricJoins.Scope} (h : (s.rules.map ruleLabel).Nodup) : identify s = .ok s := by
  unfold identify
  rw [ite_eq_left, distinct_of_nodup h]
  intro x hx y hy same
  rw [List.inj_on_of_nodup_map h hx hy same]

theorem identify_of_named {s t : ParametricJoins.Scope} (h : identifyNamed s = .ok t) :
    identify s = .ok t ∧ t = s ∧ (s.rules.map ruleLabel).Nodup := by
  unfold identifyNamed at h
  split at h
  · rename_i distinct
    obtain rfl := Except.ok.inj h
    exact ⟨identify_of_nodup distinct, rfl, distinct⟩
  · contradiction

/-! ### Theories that only add declarations

Most theories extend one other theory and only add declarations to it. Then the new declarations stand behind the old
ones, and only they have to be compared with each other: the label of a declaration contains its theory. -/

/-- The entries of the declarations that the theory `i` adds. -/
def entries {A L : Type} (i : Nat) (label : ParametricJoins.Origin → A → L) (items : List A) : Column L A :=
  items.mapIdx fun j item => ⟨⟨i, j, false⟩, label ⟨i, j, false⟩ item, item⟩

/-- The theory `i`, which adds the declarations `b` to `s`. -/
def extended (i : Nat) (s : ParametricJoins.Scope) (b : ParametricDeclarations.Block) : ParametricJoins.Scope :=
  ⟨s.sorts ++ entries i (fun _ x => x.head.name) b.sorts,
   s.constructors ++ entries i (fun _ x => x.body.label) b.constructors,
   s.judgments ++ entries i (fun _ x => x.body.form.label) b.judgments,
   s.rules ++ entries i (fun o _ => o) b.rules⟩

/-- The label of a declaration of the theory `i`. -/
def ownLabel (i : Nat) (r : Written Rule) : RuleLabel :=
  match r.body.goal with
  | .rewriting .. => .rewrite i r.body.label
  | .equation .. => .equation i r.body.label
  | .judgment .. => .inference i r.body.label

/-- The theory that a label belongs to. -/
def owner : RuleLabel → Nat
  | .rewrite i _ | .equation i _ | .inference i _ => i
  | .supplied o => o.application

theorem owner_ruleLabel (x : RuleEntry) : owner (ruleLabel x) = x.origin.application := by
  unfold ruleLabel
  split
  · rfl
  · split <;> rfl

theorem owner_ownLabel (i : Nat) (r : Written Rule) : owner (ownLabel i r) = i := by
  unfold ownLabel
  split <;> rfl

theorem ruleLabel_entries (i : Nat) (rs : List (Written Rule)) :
    (entries i (fun o _ => o) rs).map ruleLabel = rs.map (ownLabel i) := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, entries, List.getElem?_mapIdx, List.getElem?_map]
  cases rs[j]? <;> rfl

theorem assign_behind {A L : Type} (i : Nat) (label : ParametricJoins.Origin → A → L) (prior : Column L A) (items : List A)
    (labelled : ∀ e ∈ prior, e.label = label e.origin e.body) :
    assign i false label prior (prior.map (·.body) ++ items) = prior ++ entries i label items := by
  refine List.ext_getElem? fun j => ?_
  rw [assign, List.getElem?_mapIdx]
  rcases Nat.lt_or_ge j prior.length with inside | behind
  · have here := labelled _ (List.getElem_mem inside)
    rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map, List.getElem?_append_left inside,
      List.getElem?_eq_getElem inside]
    simp only [Option.map_some, Option.getD_some]
    exact congrArg some (by rw [← here])
  · rw [List.getElem?_append_right (by simpa using behind), List.getElem?_append_right behind, entries,
      List.getElem?_mapIdx, List.getElem?_eq_none behind, List.length_map]
    rfl

theorem assign_labelled {A L : Type} {i : Nat} {imported : Bool} {label : ParametricJoins.Origin → A → L} {prior : Column L A}
    {items : List A} : ∀ e ∈ assign i imported label prior items, e.label = label e.origin e.body := by
  intro e mem
  obtain ⟨j, inside, rfl⟩ := List.mem_mapIdx.mp mem
  rfl

theorem assign_owners {A L : Type} {i : Nat} {imported : Bool} {label : ParametricJoins.Origin → A → L} {prior : Column L A}
    {items : List A} {ids : List Nat} (owned : ∀ e ∈ prior, e.origin.application ∈ ids) :
    ∀ e ∈ assign i imported label prior items, e.origin.application ∈ ids ++ [i] := by
  intro e mem
  obtain ⟨j, inside, rfl⟩ := List.mem_mapIdx.mp mem
  cases found : prior[j]? with
  | none => simp
  | some p => simpa [found] using Or.inl (owned p (List.mem_of_getElem? found))

/-- What holds of every theory that has been put together from the theories `ids`: an entry has the label that its
declaration gives it, its theory is one of `ids`, and no two inferences, equations or rewrites have the same label. -/
structure Ordered (ids : List Nat) (s : ParametricJoins.Scope) : Prop where
  sorts : ∀ e ∈ s.sorts, e.label = e.body.head.name
  constructors : ∀ e ∈ s.constructors, e.label = e.body.body.label
  judgments : ∀ e ∈ s.judgments, e.label = e.body.body.form.label
  rules : ∀ e ∈ s.rules, e.label = e.origin
  owners : ∀ e ∈ s.rules, e.origin.application ∈ ids
  distinct : (s.rules.map ruleLabel).Nodup

theorem Ordered.of_issue {ids : List Nat} {i : Nat} {imported : Bool} {base : ParametricJoins.Scope}
    {b : ParametricDeclarations.Block} (owned : ∀ e ∈ base.rules, e.origin.application ∈ ids)
    (distinct : ((issue i imported base b).rules.map ruleLabel).Nodup) : Ordered (ids ++ [i]) (issue i imported base b) :=
  ⟨assign_labelled (i := i) (imported := imported) (label := fun _ (x : ParametricDecode.Family) => x.head.name),
    assign_labelled (i := i) (imported := imported) (label := fun _ (x : Written Constructor) => x.body.label),
    assign_labelled (i := i) (imported := imported)
      (label := fun _ (x : Written ParametricDecode.Judgment) => x.body.form.label),
    assign_labelled (i := i) (imported := imported) (label := fun o (_ : Written Rule) => o),
    assign_owners (i := i) (imported := imported) (label := fun o (_ : Written Rule) => o) owned, distinct⟩

theorem Ordered.more {ids more : List Nat} {s : ParametricJoins.Scope} (h : Ordered ids s) :
    Ordered (ids ++ more) s :=
  {h with owners := fun e mem => List.mem_append_left _ (h.owners e mem)}

theorem issue_behind {ids : List Nat} {i : Nat} {base : ParametricJoins.Scope} (h : Ordered ids base)
    (b : ParametricDeclarations.Block) : issue i false base (append base.spelling b) = extended i base b := by
  simp only [issue, append, ParametricJoins.Scope.spelling, extended]
  rw [assign_behind i _ base.sorts _ h.sorts, assign_behind i _ base.constructors _ h.constructors,
    assign_behind i _ base.judgments _ h.judgments, assign_behind i _ base.rules _ h.rules]

theorem extended_distinct {ids : List Nat} {i : Nat} {base : ParametricJoins.Scope} (h : Ordered ids base)
    (new : i ∉ ids) {b : ParametricDeclarations.Block} (own : (b.rules.map (ownLabel i)).Nodup) :
    ((extended i base b).rules.map ruleLabel).Nodup := by
  rw [extended, List.map_append, ruleLabel_entries]
  refine List.nodup_append.mpr ⟨h.distinct, own, fun x hx y hy same => new ?_⟩
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hx
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hy
  have owners := congrArg owner same
  rw [owner_ruleLabel, owner_ownLabel] at owners
  exact owners ▸ h.owners e mem

/-- Add the declarations of the theory `i`. If it extends at most one theory (`single`) and only adds declarations, they
are put behind the old ones. -/
def receiveNamed (single : Bool) (i : Nat) (base : ParametricJoins.Scope) :
    Contribution → Decode ParametricJoins.Scope
  | .closed b => identifyNamed (issue i true base (append base.spelling b))
  | .own bs =>
    match single, bs with
    | true, [.extend b] =>
      if (b.rules.map (ownLabel i)).Nodup then .ok (extended i base b) else .error "two declarations have the same name"
    | _, bs => do identifyNamed (issue i false base (← bs.foldlM grow base.spelling))

theorem receive_of_named {ids : List Nat} {single : Bool} {i : Nat} {base t : ParametricJoins.Scope}
    (owned : ∀ e ∈ base.rules, e.origin.application ∈ ids) (ordered : single = true → Ordered ids base)
    (new : i ∉ ids) {c : Contribution} (h : receiveNamed single i base c = .ok t) :
    receive i base c = .ok t ∧ Ordered (ids ++ [i]) t := by
  have general : ∀ bs : List (ParametricExports.Action ParametricDeclarations.Block),
      (do identifyNamed (issue i false base (← bs.foldlM grow base.spelling))) = .ok t →
        receive i base (.own bs) = .ok t ∧ Ordered (ids ++ [i]) t := by
    intro bs h
    obtain ⟨b, grown, h⟩ := bind_ok h
    obtain ⟨same, rfl, distinct⟩ := identify_of_named h
    refine ⟨?_, .of_issue owned distinct⟩
    change (bs.foldlM grow base.spelling >>= fun b => identify (issue i false base b)) = _
    rw [grown]
    exact same
  cases c with
  | closed b =>
    obtain ⟨_, rfl, distinct⟩ := identify_of_named h
    exact ⟨rfl, .of_issue owned distinct⟩
  | own bs =>
    unfold receiveNamed at h
    split at h
    · contradiction
    · rename_i same
      obtain rfl := Contribution.own.inj same
      split at h
      · rename_i b
        split at h
        · rename_i own
          obtain rfl := Except.ok.inj h
          have start := ordered rfl
          have same := issue_behind start (i := i) b
          have distinct := extended_distinct start new own
          refine ⟨?_, same ▸ .of_issue owned (same ▸ distinct)⟩
          change identify (issue i false base (append base.spelling b)) = _
          rw [same]
          exact identify_of_nodup distinct
        · contradiction
      · exact general _ h

theorem mem_of_lookup {A : Type} {i : Nat} {s : A} {seen : List (Nat × A)} (found : seen.lookup i = some s) :
    (i, s) ∈ seen := by
  obtain ⟨before, after, rfl, _⟩ := List.lookup_eq_some_iff.mp found
  simp

theorem visible_owned {ids : List Nat} {seen : List (Nat × ParametricJoins.Scope)}
    (owned : ∀ p ∈ seen, ∀ e ∈ p.2.rules, e.origin.application ∈ ids) :
    ∀ {is : List Nat} {s : ParametricJoins.Scope}, visible seen is = .ok s →
      ∀ e ∈ s.rules, e.origin.application ∈ ids := by
  have one : ∀ {i : Nat} {s : ParametricJoins.Scope}, parent seen i = .ok s →
      ∀ e ∈ s.rules, e.origin.application ∈ ids := by
    intro i s h
    unfold parent at h
    split at h
    · rename_i found
      obtain rfl := Except.ok.inj h
      exact owned (i, _) (mem_of_lookup found)
    · contradiction
  intro is
  induction is with
  | nil => intro s h; obtain rfl := Except.ok.inj h; exact fun _ mem => nomatch mem
  | cons i rest ih =>
    intro s h
    cases rest with
    | nil => exact one h
    | cons j rest =>
      obtain ⟨l, left, h⟩ := bind_ok h
      obtain ⟨r, right, h⟩ := bind_ok h
      obtain ⟨_, rfl⟩ := (ParametricJoins.join_iff ..).mp h
      intro e mem
      rcases List.mem_append.mp (List.mem_eraseDups.mp mem) with here | here
      · exact one left e here
      · exact ih right e here

theorem visible_ordered {ids : List Nat} {seen : List (Nat × ParametricJoins.Scope)}
    (ordered : ∀ p ∈ seen, Ordered ids p.2) {is : List Nat} (single : decide (is.length ≤ 1) = true)
    {s : ParametricJoins.Scope} (h : visible seen is = .ok s) : Ordered ids s := by
  match is, single, h with
  | [], _, h =>
    obtain rfl := Except.ok.inj h
    exact ⟨fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m), fun _ m => (nomatch m),
      fun _ m => (nomatch m), List.nodup_nil⟩
  | [i], _, h =>
    change parent seen i = _ at h
    unfold parent at h
    split at h
    · rename_i found
      obtain rfl := Except.ok.inj h
      exact ordered (i, _) (mem_of_lookup found)
    · contradiction
  | _ :: _ :: _, single, _ => simp at single

def assembleNamed (checks : List (List Nat)) (seen : List (Nat × ParametricJoins.Scope)) :
    List Link → List Contribution → Decode ParametricJoins.Scope
  | site :: links, b :: bs => do
    if (seen.lookup site.id).isSome then throw "two applications have the same origin"
    let base ← visible seen site.parents
    let next ← receiveNamed (decide (site.parents.length ≤ 1)) site.id base b
    assembleNamed checks (seen ++ [(site.id,next)]) links bs
  | links, bs => assemble checks seen links bs

theorem assemble_of_ordered {checks : List (List Nat)} {t : ParametricJoins.Scope} :
    ∀ {links : List Link} {bs : List Contribution} {seen : List (Nat × ParametricJoins.Scope)},
      (∀ p ∈ seen, Ordered (seen.map Prod.fst) p.2) →
        assembleNamed checks seen links bs = .ok t → assemble checks seen links bs = .ok t
  | site :: links, b :: bs, seen, ordered, h => by
      unfold assembleNamed at h
      unfold assemble
      split at h
      · contradiction
      · rename_i fresh
        rw [ite_eq_right fresh]
        obtain ⟨base, look, h⟩ := bind_ok h
        obtain ⟨next, received, h⟩ := bind_ok h
        have new : site.id ∉ seen.map Prod.fst := fun mem => fresh (List.lookup_isSome_iff.mpr (by
          obtain ⟨p, inside, same⟩ := List.mem_map.mp mem
          exact ⟨p, inside, by simp [same]⟩))
        obtain ⟨here, later⟩ := receive_of_named (visible_owned (fun p mem => (ordered p mem).owners) look)
          (fun single => visible_ordered ordered single look) new received
        change (visible seen site.parents >>= _) = _
        rw [look]
        change (receive site.id base b >>= _) = _
        rw [here]
        refine assemble_of_ordered (fun p mem => ?_) h
        rw [List.map_append]
        rcases List.mem_append.mp mem with old | last
        · exact (ordered p old).more
        · rw [List.mem_singleton.mp last]
          exact later
  | [], [], _, _, h => h
  | [], _ :: _, _, _, h => h
  | _ :: _, [], _, _, h => h

theorem assemble_of_named {checks : List (List Nat)} {t : ParametricJoins.Scope} {links : List Link}
    {bs : List Contribution} (h : assembleNamed checks [] links bs = .ok t) : assemble checks [] links bs = .ok t :=
  assemble_of_ordered (fun _ mem => nomatch mem) h

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations
open ParametricAssembly (Entry Dependency provide assembleNamed assemble_of_named)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

/-- Read a page whose declarations have different names, by operations that the kernel evaluates. -/
def readNamed (library : List (String × Decode Dependency)) (entry : Entry Batch) : Decode ParametricAssembly.Export := do
  let parts ← entry.inputs.mapM (provide (fun file => library.lookup file) Except.ok)
  let result ← assembleNamed entry.checks [] entry.links parts
  let checked ← extendR ⟨[],{}⟩ result.readingR
  return ⟨entry.target,checked⟩

/-- **The loader reads what this reading reads.** -/
theorem read_of_named {library : List (String × Decode Dependency)} {entry : Entry Batch}
    {e : ParametricAssembly.Export}
    (h : readNamed library entry = .ok e) : read library entry = .ok e := by
  obtain ⟨parts, provided, h⟩ := bind_ok h
  obtain ⟨result, assembled, h⟩ := bind_ok h
  change (entry.inputs.mapM (provide (fun file => library.lookup file) Except.ok) >>= _) = _
  rw [provided]
  change (ParametricAssembly.assemble entry.checks [] entry.links parts >>= _) = _
  rw [assemble_of_named assembled]
  change (extend ⟨[],{}⟩ result.reading >>= _) = _
  rw [extend_eq, ParametricJoins.Scope.reading_eq]
  exact h

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDeclarations
