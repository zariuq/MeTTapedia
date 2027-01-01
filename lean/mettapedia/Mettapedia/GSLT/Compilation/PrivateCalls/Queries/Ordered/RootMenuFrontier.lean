module

public import Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.RootMenuOrder
public import Mettapedia.GSLT.Control.LocalStrategyOccurrences
public import Std.Data.HashMap.Lemmas

/-! # The frontier of an open root menu

The completed part of a producer determines its consecutive prefix.
An independent witness can rule out empty fallthrough before that
prefix is nonempty. Neither fact certifies later replies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.RootMenuFrontier

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open EvaluationPremiseMachine (Table Answers scan run runAt table row? Clause)
open Control.LocalStrategy.Occurrences (rank rank_lt rank_append rank_prepend)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (sourceHeight)

def headDeclaration (head : String) (entry : RewriteRule × Nat) : Option Nat :=
  match entry.1.left with
  | .apply label _ => if label == head then some entry.2 else none
  | _ => none

def headDeclarations (l : LanguageDef.Source) (head : String) : List Nat :=
  l.rewrites.zipIdx.filterMap (headDeclaration head)

def declarationGroups : List (RewriteRule × Nat) → Std.HashMap String (List Nat)
  | [] => {}
  | (source,i) :: rest =>
    let groups := declarationGroups rest
    match source.left with
    | .apply head _ => groups.insert head (i :: groups.getD head [])
    | _ => groups

theorem declarationGroups_read (entries : List (RewriteRule × Nat)) (head : String) :
    (declarationGroups entries).getD head [] = entries.filterMap (headDeclaration head) := by
  induction entries with
  | nil => simp [declarationGroups]
  | cons entry rest ih =>
    obtain ⟨source,i⟩ := entry
    cases shape : source.left <;> simp only [declarationGroups,List.filterMap_cons,headDeclaration,shape]
    all_goals try exact ih
    case apply label fields =>
      rw [Std.HashMap.getD_insert]
      by_cases named : label = head
      · subst label
        simp [ih]
      · simp [named,ih]

def keepPremisedGroup (all active : Std.HashMap String (List Nat)) (source : RewriteRule) :
    Std.HashMap String (List Nat) :=
  match source.left with
  | .apply head _ => if source.premises.isEmpty then active else active.insert head (all.getD head [])
  | _ => active

/-- Menus without recursive premise work can use one complete call. -/
def premisedGroups (l : LanguageDef.Source) : Std.HashMap String (List Nat) :=
  l.rewrites.foldl (keepPremisedGroup (declarationGroups l.rewrites.zipIdx)) {}

theorem premisedGroups_read (l : LanguageDef.Source) (head : String) :
    (premisedGroups l).getD head [] = [] ∨
      (premisedGroups l).getD head [] = headDeclarations l head := by
  let all := declarationGroups l.rewrites.zipIdx
  have preserved (sources : List RewriteRule) (initial : Std.HashMap String (List Nat))
      (known : initial.getD head [] = [] ∨ initial.getD head [] = all.getD head []) :
      (sources.foldl (keepPremisedGroup all) initial).getD head [] = [] ∨
        (sources.foldl (keepPremisedGroup all) initial).getD head [] = all.getD head [] := by
    induction sources generalizing initial with
    | nil => exact known
    | cons source rest ih =>
      apply ih
      cases shape : source.left <;> simp [keepPremisedGroup,shape,known]
      next label fields =>
        by_cases noPremises : source.premises = []
        · simpa [noPremises] using known
        · simp only [noPremises,reduceIte,Std.HashMap.getD_insert]
          split
          · rename_i equal
            obtain rfl : label = head := beq_iff_eq.mp equal
            exact .inr rfl
          · exact known
  rw [headDeclarations,← declarationGroups_read]
  exact preserved _ _ (.inl (by simp))

def declaration (code : Table) (call : Pattern → Answers) (subject : Pattern) (ordinal : Nat) :
    Answers :=
  match code[ordinal]?.join with
  | none => []
  | some clause => clause.fire ordinal call subject

theorem direct_hit {code : Table} {clause : Clause} {ordinal : Nat}
    (present : code[ordinal]?.join = some clause) (inRange : ordinal < code.length)
    (direct : clause.requests = []) (probe call : Pattern → Answers)
    {subject : Pattern} {answer : Witness × Pattern}
    (witness : answer ∈ clause.fire ordinal probe subject) :
    answer ∈ scan code call subject := by
  have same : clause.fire ordinal probe subject = clause.fire ordinal call subject := by
    simp only [Clause.fire,direct,EvaluationPremiseMachine.resume]
  rw [same] at witness
  apply List.mem_flatMap.mpr
  exact ⟨ordinal,List.mem_range.mpr inRange,by simpa [present] using witness⟩

private theorem outside_head {l : LanguageDef.Source} (qualified : ClosedPremises.Program l)
    {entry : RewriteRule × Nat} (present : entry ∈ l.rewrites.zipIdx) (head : String)
    (notOffered : headDeclaration head entry = none) (call : Pattern → Answers) (fields : List Pattern) :
    declaration (table l) call (.apply head fields) entry.2 = [] := by
  obtain ⟨source,i⟩ := entry
  have atIndex : l.rewrites[i]? = some source := List.mk_mem_zipIdx_iff_getElem?.mp present
  have armIndex := atIndex
  rw [← qualified.inventory,List.getElem?_map] at armIndex
  obtain ⟨arm,there,rfl⟩ := Option.map_eq_some_iff.mp armIndex
  obtain ⟨different,args,shape⟩ := arm.head
  have unequal : (different == head) = false := by
    cases eq : different == head
    · rfl
    · simp [headDeclaration,shape,eq] at notOffered
  simp only [declaration,table,List.getElem?_map,atIndex, row?,arm.requests,Option.map_some,Option.join_some]
  rw [Clause.fire,matchRule_eq_matchPattern arm.capture]
  simp [shape,matchPattern,unequal]

/-- Selecting the active constructor's declarations retains the entire
source menu in declaration order. -/
theorem scan_by_head {l : LanguageDef.Source} (qualified : ClosedPremises.Program l)
    (call : Pattern → Answers) (head : String) (fields : List Pattern) :
    scan (table l) call (.apply head fields) =
      (headDeclarations l head).flatMap (declaration (table l) call (.apply head fields)) := by
  unfold headDeclarations
  rw [List.filterMap_eq_flatMap_toList,List.flatMap_assoc]
  have counts : l.rewrites.zipIdx.map Prod.snd = List.range (table l).length := by
    rw [List.zipIdx_map_snd,table,List.length_map,List.range_eq_range']
  have scanIndex : scan (table l) call (.apply head fields) =
      l.rewrites.zipIdx.flatMap (fun entry => declaration (table l) call (.apply head fields) entry.2) := by
    rw [scan,← counts,List.flatMap_map]
    rfl
  rw [scanIndex]
  apply List.flatMap_congr
  intro entry present
  cases offered : headDeclaration head entry with
  | none => simpa [offered] using outside_head qualified present head offered call fields
  | some i =>
    obtain ⟨source,index⟩ := entry
    cases reading : source.left <;> simp [headDeclaration,reading] at offered
    simp [offered.2]

theorem scan_split (code : Table) (call : Pattern → Answers) (subject : Pattern) (done_ : Nat) :
    scan code call subject =
      ((List.range code.length).take done_).flatMap (declaration code call subject) ++
        ((List.range code.length).drop done_).flatMap (declaration code call subject) := by
  rw [← List.flatMap_append,List.take_append_drop]
  rfl

theorem closed_menu_split {l : LanguageDef.Source} {subject : Pattern} {round : Nat}
    (height : sourceHeight subject = round+1) (done_ : Nat) :
    run (table l) subject =
      ((List.range (table l).length).take done_).flatMap (declaration (table l) (runAt (table l) round) subject) ++
        ((List.range (table l).length).drop done_).flatMap (declaration (table l) (runAt (table l) round) subject) := by
  unfold run
  rw [height,runAt]
  exact scan_split _ _ _ _

variable {A : Type}

structure MenuPrefix (menu : List A) where
  ready : List A
  remaining : List A
  split : ready ++ remaining = menu
  hit : Option (Fin menu.length)

def MenuPrefix.nonempty {menu : List A} (prefix_ : MenuPrefix menu) : Bool :=
  !prefix_.ready.isEmpty || prefix_.hit.isSome

theorem MenuPrefix.nonempty_sound {menu : List A} (prefix_ : MenuPrefix menu)
    (evidence : prefix_.nonempty = true) : menu ≠ [] := by
  intro empty
  have ready := (List.append_eq_nil_iff.mp (prefix_.split.trans empty)).1
  cases witness : prefix_.hit with
  | none => simp [MenuPrefix.nonempty,ready,witness] at evidence
  | some slot => have impossible := slot.isLt; simp [empty] at impossible

def MenuPrefix.address {menu : List A} (prefix_ : MenuPrefix menu) (parent : List Nat) : List Nat :=
  if prefix_.nonempty then parent ++ [prefix_.ready.length] else parent

private theorem slot_le (parent : List Nat) {i j : Nat} (ordered : i ≤ j) :
    rank (parent ++ [i]) ≤ rank (parent ++ [j]) := by
  rcases Nat.lt_or_eq_of_le ordered with strict | rfl
  · exact ((rank_prepend parent [i] [j]).mpr
      (rank_lt.mpr ((List.shortlex_singleton_iff _ _).mpr strict))).le
  · exact le_rfl

theorem MenuPrefix.bounds_unseen {menu : List A} (prefix_ : MenuPrefix menu) (parent tail : List Nat)
    (pending : Fin menu.length) (unseen : prefix_.ready.length ≤ pending.val) :
    rank (prefix_.address parent) ≤ rank (parent ++ [pending.val] ++ tail) := by
  by_cases hit : prefix_.nonempty = true
  · simpa [MenuPrefix.address,hit] using
      (slot_le parent unseen).trans (rank_append (parent ++ [pending.val]) tail)
  · simpa [MenuPrefix.address,hit] using
      (rank_append parent [pending.val]).trans (rank_append (parent ++ [pending.val]) tail)

theorem MenuPrefix.fallthrough_address {menu : List A} (prefix_ : MenuPrefix menu)
    (empty : menu = []) (parent : List Nat) : prefix_.address parent = parent := by
  unfold MenuPrefix.address
  split
  next evidence => exact (prefix_.nonempty_sound evidence empty).elim
  next => rfl

theorem MenuPrefix.peer_before {menu : List A} (prefix_ : MenuPrefix menu) (parent peer : List Nat)
    (same : parent.length = peer.length) (hit : prefix_.nonempty = true) :
    rank peer < rank (prefix_.address parent) := by
  simp only [MenuPrefix.address,hit,ite_true]
  apply rank_lt.mpr
  apply List.Shortlex.of_length_lt
  simp [same]

theorem MenuPrefix.address_mono {menu : List A} (earlier later : MenuPrefix menu) (parent : List Nat)
    (grew : earlier.ready.length ≤ later.ready.length)
    (retained : earlier.nonempty = true → later.nonempty = true) :
    rank (earlier.address parent) ≤ rank (later.address parent) := by
  by_cases old : earlier.nonempty = true
  · simpa [MenuPrefix.address,old,retained old] using slot_le parent grew
  · by_cases new : later.nonempty = true
    · simpa [MenuPrefix.address,old,new] using rank_append parent [later.ready.length]
    · simp [MenuPrefix.address,old,new]

/-- Insertion into a residual cursor changes neither the position nor
the order of a later parent's child block. -/
theorem child_blocks_ordered {first second : List Nat} (same : first.length = second.length)
    (before : rank first < rank second) (i j : Nat) :
    rank (first ++ [i]) < rank (second ++ [j]) := by
  have lex := (List.shortlex_iff_lex same).mp (rank_lt.mp before)
  apply rank_lt.mpr
  apply List.Shortlex.of_lex (by simp [same])
  clear before
  induction lex with
  | nil => simp at same
  | rel edge => exact .rel edge
  | cons _ ih => exact .cons (ih (by simpa using same))

variable {B : Type}

def joined (inputs : List A) (next : A → List B) : List (A × B) :=
  inputs.flatMap fun input => (next input).map (input, ·)

/-- A prefix inside the current premise continuation is a prefix of
the whole ordered join. The left input remains attached to every reply. -/
def joinedPrefix (closed : List A) (current : A) (later : List A) (next : A → List B)
    (inner : MenuPrefix (next current)) : MenuPrefix (joined (closed ++ current :: later) next) where
  ready := joined closed next ++ inner.ready.map (current, ·)
  remaining := inner.remaining.map (current, ·) ++ joined later next
  split := by
    simp only [joined,List.flatMap_append,List.flatMap_cons]
    rw [List.append_assoc,← List.append_assoc (inner.ready.map _),← List.map_append,inner.split]
  hit := inner.hit.map fun index =>
    ⟨(joined closed next).length + index.val,by
      have small := index.isLt
      simp only [joined,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_map]
      omega⟩

theorem joinedPrefix_hit {closed : List A} {current : A} {later : List A} {next : A → List B}
    (inner : MenuPrefix (next current)) (observed : inner.nonempty = true) :
    (joinedPrefix closed current later next inner).nonempty = true := by
  cases ready : inner.ready with
  | cons => simp [MenuPrefix.nonempty,joinedPrefix,ready]
  | nil =>
    cases hit : inner.hit with
    | none => simp [MenuPrefix.nonempty,ready,hit] at observed
    | some index => simp [MenuPrefix.nonempty,joinedPrefix,hit]

/-- Checking the available candidates can discard any of them. A hit
outside the ready list requires its own post-check evidence. -/
def MenuPrefix.checked {menu : List A} (prefix_ : MenuPrefix menu) (check : A → Option B) :
    MenuPrefix (menu.filterMap check) where
  ready := prefix_.ready.filterMap check
  remaining := prefix_.remaining.filterMap check
  split := by rw [← List.filterMap_append,prefix_.split]
  hit := none

theorem MenuPrefix.checked_keeps_parent {menu : List A} (prefix_ : MenuPrefix menu)
    (check : A → Option B) (noReply : prefix_.ready.filterMap check = []) (parent : List Nat) :
    (prefix_.checked check).address parent = parent := by
  simp [MenuPrefix.address,MenuPrefix.nonempty,MenuPrefix.checked,noReply]

theorem MenuPrefix.checked_has_child {menu : List A} (prefix_ : MenuPrefix menu)
    (check : A → Option B) {candidate : A} {reply : B}
    (offered : candidate ∈ prefix_.ready) (verified : check candidate = some reply) (parent : List Nat) :
    (prefix_.checked check).address parent = parent ++ [(prefix_.ready.filterMap check).length] := by
  have known := List.mem_filterMap.mpr ⟨candidate,offered,verified⟩
  cases read : prefix_.ready.filterMap check with
  | nil => simp [read] at known
  | cons first rest => simp [MenuPrefix.address,MenuPrefix.nonempty,MenuPrefix.checked,read]

/-- In declaration order, a left choice is held fixed until its right
continuation is exhausted. Identical replies still occupy distinct ports. -/
def premiseTuples : List (List A) → List (List A)
  | [] => [[]]
  | choices :: rest => (joined choices (fun _ => premiseTuples rest)).map fun (first,tail) => first :: tail

theorem premiseTuples_empty_port (left right : List (List A)) :
    premiseTuples (left ++ [] :: right) = [] := by
  induction left with
  | nil => simp [premiseTuples,joined]
  | cons choices left ih => simp [premiseTuples,joined,ih]

/-- A suspended continuation certifies the exact candidate prefix.
Applying the compiled check to it certifies the public prefix. -/
def checkedPremisePrefix {C : Type} (closed : List A) (current : A) (later : List A)
    (tail : List (List A)) (inner : MenuPrefix (premiseTuples tail)) (check : List A → Option C) :
    MenuPrefix ((premiseTuples ((closed ++ current :: later) :: tail)).filterMap check) :=
  let candidates := joinedPrefix closed current later (fun _ => premiseTuples tail) inner
  (show MenuPrefix (premiseTuples ((closed ++ current :: later) :: tail)) from
    { ready := candidates.ready.map fun (first,rest) => first :: rest
      remaining := candidates.remaining.map fun (first,rest) => first :: rest
      split := by simp only [← List.map_append,candidates.split,premiseTuples]
      hit := none }).checked check

example : (premiseTuples ([[0,0],[1,1]] : List (List Nat))).length = 4 := rfl

example : ((checkedPremisePrefix [] 0 [1] [[2,3]]
    ⟨[[2]], [[3]], rfl, none⟩ (fun _ => (none : Option Nat))).address [0]) = [0] := rfl

private def laterHit : MenuPrefix [1,2] := ⟨[],[1,2],rfl,some ⟨1,by decide⟩⟩

example : laterHit.address [0] = [0,0] ∧ rank [1] < rank (laterHit.address [0]) :=
  ⟨rfl,laterHit.peer_before [0] [1] rfl rfl⟩

example : ¬ rank [0,1] < rank (laterHit.address [0]) := by
  exact not_lt_of_ge (laterHit.bounds_unseen [0] [] ⟨1,by decide⟩ (by decide))

example : (MenuPrefix.mk [] [] rfl none : MenuPrefix ([] : List Nat)).address [0] = [0] := rfl

end Mettapedia.GSLT.Compilation.PrivateCalls.Queries.Ordered.RootMenuFrontier
