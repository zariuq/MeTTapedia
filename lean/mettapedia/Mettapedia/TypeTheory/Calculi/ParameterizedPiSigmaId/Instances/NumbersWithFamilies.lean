module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.NumbersWithIdentityConversion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.WrittenEliminator
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.RecursorDerivation
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Checking
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.LocalAgreement
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.RootReflection
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.DependentFields
import all Init.Prelude

/-!
# Successive inductive declarations in the tower with based identity

Each block checks the field types, constructor telescopes and recursor
in successive signatures. Fields may mention earlier families with
their computations. The combined table determines the type, role
and reduction of every constant. The same names must be distinct across
all blocks, including the recursors and the identity eliminator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.NumbersWithFamilies

open Mettapedia.TypeTheory.UniverseLevel (LevelExpr)
open NumbersWithIdentity (Levels J)
open TowerNumbersModel (num numRec zero succ)

structure Block where
  name : DeclName
  elim : DeclName
  ctors : List (DeclName × List (Field Tower.Head))
  universeLevel : LevelExpr ℕ
  motive : LevelExpr ℕ

structure Entry where
  type : Tm Tower.Head 0
  role : Role Tower.Head
  root : RootComputation Tower.Head

abbrev Table := List (DeclName × Entry)

def Block.head (b : Block) : Entry :=
  ⟨.head (.sort b.universeLevel), .inductive b.ctors, .empty⟩

def Block.method (b : Block) : Entry :=
  ⟨recType b.name (.sort b.motive) b.ctors,
    .computes (b.ctors.length + 2) (.split (b.ctors.length + 1) .constructor fun _ => .leaf),
    iotaComputation b.elim b.ctors⟩

def Block.intro (b : Block) (fs : List (Field Tower.Head)) : Entry :=
  ⟨ctorType b.name fs, .constructor fs.length, .empty⟩

def Block.entries (b : Block) : Table :=
  (b.name, b.head) :: (b.elim, b.method) :: b.ctors.map fun p => (p.1, b.intro p.2)

def path (l : Levels) : Entry :=
  ⟨elimType (.sort l.carrier) (.sort l.motive),
    .computes 6 (.split 5 .constructor fun _ => .leaf), eliminatorComputation J⟩

def table (l : Levels) (bs : List Block) : Table := (J,path l) :: bs.flatMap Block.entries

def rootsOf (es : Table) : List (DeclName × RootComputation Tower.Head) :=
  es.map fun p => (p.1, p.2.root)

def snapshot (es : Table) : Rules Tower.Head :=
  { Tower.rules with
    constantType := fun name => (es.lookup name).map Entry.type
    computation := RootComputation.unionAll (rootsOf es) }

/-- The two intermediate signatures make the head and then all the
constructors visible. Neither exposes the eliminator for this block. -/
def Block.first (b : Block) (past : Table) := past ++ [(b.name, b.head)]

def Block.second (b : Block) (past : Table) :=
  b.first past ++ b.ctors.map fun p => (p.1, b.intro p.2)

/-- A payload is closed in its local variables. It may use any type,
constructor or computation already installed at this stage. -/
def Fields (R : Rules Tower.Head) (b : Block) : Prop :=
  ∀ {k fs F}, (k,fs) ∈ b.ctors → Field.closed F ∈ fs →
    Typed R .nil F (.head (.sort b.universeLevel))

/-- Induction on the actual declaration order. The new block can
recur directly. It cannot confer typing on its own payloads. -/
inductive Ordered (l : Levels) : List Block → Prop where
  | start : Ordered l []
  | extend {bs : List Block} {b : Block} :
      Ordered l bs → Fields (snapshot (table l bs)) b → Ordered l (bs ++ [b])

structure Library (l : Levels) where
  blocks : List Block
  distinct : ((table l blocks).map Prod.fst).Nodup
  ordered : Ordered l blocks

variable {l : Levels} (s : Library l) {b : Block} {k : DeclName}
  {fs : List (Field Tower.Head)} {e : Entry}

private theorem lookup_mem {α : Type} {xs : List (DeclName × α)} {a : α}
    (h : xs.lookup k = some a) : (k,a) ∈ xs := by
  obtain ⟨before,after,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_append_right _ (List.mem_cons_self ..)

private theorem find {α : Type} {xs : List (DeclName × α)} {a : α}
    (nd : (xs.map Prod.fst).Nodup) (h : (k,a) ∈ xs) : xs.lookup k = some a := by
  induction xs with
  | nil => contradiction
  | cons p tail ih =>
    obtain ⟨name,x⟩ := p
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp h with eq | mem
    · cases eq
      exact List.lookup_cons_self
    · have ne : k ≠ name := by
        intro eq
        subst name
        exact absent (List.mem_map.mpr ⟨_,mem,rfl⟩)
      simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr ne] using ih rest mem

def entries : Table := table l s.blocks

def computations := rootsOf (entries s)

def rules := snapshot (entries s)

theorem Fields.mono {U V : Rules Tower.Head} (small : Fields U b) (sub : RulesSub U V) :
    Fields V b := fun row field => Derivable.mono sub (small row field)

theorem snapshot_lookup {es : Table} {type : Tm Tower.Head 0}
    (known : (snapshot es).constantType k = some type) :
    ∃ a : Entry, (k,a) ∈ es ∧ a.type = type := by
  change (es.lookup k).map Entry.type = _ at known
  obtain ⟨a,lookup,eq⟩ := Option.map_eq_some_iff.mp known
  exact ⟨a,lookup_mem lookup,eq⟩

theorem snapshot_declared {es : Table} (nd : (es.map Prod.fst).Nodup)
    (mem : (k,e) ∈ es) : (snapshot es).constantType k = some e.type := by
  change (es.lookup k).map Entry.type = _
  rw [find nd mem]
  rfl

/-- Inclusion preserves earlier types and earlier reductions. -/
theorem snapshot_sub {xs ys : Table} (nd : (ys.map Prod.fst).Nodup) (inclusion : xs ⊆ ys) :
    RulesSub (snapshot xs) (snapshot ys) where
  headTyping := id
  isUniverse := id
  join := id
  cumulative := id
  headEq := id
  constantType := by
    intro name type known
    obtain ⟨a,mem,rfl⟩ := snapshot_lookup known
    exact snapshot_declared nd (inclusion mem)
  computation := by
    intro n x y step
    obtain ⟨p,mem,step⟩ := RootComputation.unionAll_step (cs := rootsOf xs) step
    obtain ⟨a,inside,rfl⟩ := List.mem_map.mp mem
    exact RootComputation.step_unionAll (cs := rootsOf ys)
      (entry := (a.1,a.2.root)) (List.mem_map.mpr ⟨a,inclusion inside,rfl⟩) step

theorem table_extend (l : Levels) (bs : List Block) (b : Block) :
    table l (bs ++ [b]) = table l bs ++ b.entries := by
  simp [table,List.flatMap_append]

theorem Block.prefixes (b : Block) (past : Table) :
    (b.second past).Sublist (past ++ b.entries) := by
  rw [Block.second,Block.first,List.append_assoc]
  apply List.Sublist.append_left
  exact .cons_cons _ (.cons _ (List.Sublist.refl _))

def roles : Roles Tower.Head := fun name =>
  match (entries s).lookup name with
  | some a => a.role
  | none => .rigid

theorem member_iff :
    (k,e) ∈ entries s ↔ (k = J ∧ e = path l) ∨ ∃ b ∈ s.blocks,
      (k = b.name ∧ e = b.head) ∨ (k = b.elim ∧ e = b.method) ∨
      ∃ fs, (k,fs) ∈ b.ctors ∧ e = b.intro fs := by
  simp only [entries, table, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, Block.entries,
    List.mem_map, Prod.exists]
  grind

theorem declared (mem : (k,e) ∈ entries s) : (rules s).constantType k = some e.type := by
  change ((entries s).lookup k).map Entry.type = _
  simp only [find (xs := entries s) s.distinct mem, Option.map_some]

theorem role (mem : (k,e) ∈ entries s) : roles s k = e.role := by
  unfold roles
  rw [find (xs := entries s) s.distinct mem]

theorem head_mem (h : b ∈ s.blocks) : (b.name,b.head) ∈ entries s :=
  (member_iff s).mpr (.inr ⟨b,h,.inl ⟨rfl,rfl⟩⟩)

theorem elim_mem (h : b ∈ s.blocks) : (b.elim,b.method) ∈ entries s :=
  (member_iff s).mpr (.inr ⟨b,h,.inr (.inl ⟨rfl,rfl⟩)⟩)

theorem ctor_mem (h : b ∈ s.blocks) (m : (k,fs) ∈ b.ctors) : (k,b.intro fs) ∈ entries s :=
  (member_iff s).mpr (.inr ⟨b,h,.inr (.inr ⟨fs,m,rfl⟩)⟩)

theorem path_mem : (J,path l) ∈ entries s := List.mem_cons_self ..

theorem block_keys (h : b ∈ s.blocks) :
    (b.ctors.map Prod.fst).Nodup ∧ b.name ∉ b.ctors.map Prod.fst := by
  obtain ⟨before,after,eq⟩ := List.append_of_mem h
  have nd := s.distinct
  rw [eq] at nd
  simp only [table, List.map_cons, List.nodup_cons, List.flatMap_append, List.flatMap_cons,
    List.map_append] at nd
  have part := nd.2.of_append_right.of_append_left
  simp only [Block.entries, List.map_cons, List.nodup_cons, List.map_map,
    Function.comp_def, List.mem_cons, not_or] at part
  exact ⟨part.2.2,part.1.2⟩

theorem inductive_role {T : DeclName} {cs : List (DeclName × List (Field Tower.Head))}
    (h : roles s T = .inductive cs) : ∃ b ∈ s.blocks, T = b.name ∧ cs = b.ctors := by
  unfold roles at h
  split at h
  · rename_i e found
    rcases (member_iff s).mp (lookup_mem found) with ⟨_,rfl⟩ | ⟨b,hb,⟨rfl,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩⟩
    · contradiction
    · exact ⟨b,hb,rfl,(Role.inductive.inj h).symm⟩
    · contradiction
    · contradiction
  · contradiction

theorem constructors : ConstructorsDeclared (roles s) where
  arity := by
    intro T cs k fs ht mem
    obtain ⟨b,hb,rfl,rfl⟩ := inductive_role s ht
    exact role s (ctor_mem s hb mem)
  distinct := by
    intro T cs ht
    obtain ⟨b,hb,rfl,rfl⟩ := inductive_role s ht
    exact (block_keys s hb).1

theorem running {n : ℕ} {a z : Tm Tower.Head n}
    (mem : (k,e) ∈ entries s) (h : e.root.step a z) :
    (rules s).computation.step a z :=
  RootComputation.step_unionAll (cs := computations s) (entry := (k,e.root))
    (List.mem_map.mpr ⟨_,mem,rfl⟩) h

theorem included_entries {t : Library l} (inc : s.blocks ⊆ t.blocks) :
    entries s ⊆ entries t := by
  intro p h
  rcases p with ⟨key,value⟩
  rcases (member_iff s).mp h with old | ⟨d,hd,m⟩
  · exact (member_iff t).mpr (.inl old)
  · exact (member_iff t).mpr (.inr ⟨d,inc hd,m⟩)

theorem extension {t : Library l} (inc : s.blocks ⊆ t.blocks) : RulesSub (rules s) (rules t) :=
  snapshot_sub t.distinct (included_entries s inc)

theorem components (mem : (k,e) ∈ entries s) :
    HeadedBy k e.root ∧ SpineShaped (roles s) e.root ∧ Deterministic e.root := by
  rcases (member_iff s).mp mem with ⟨rfl,rfl⟩ | ⟨b,hb,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨_,_,rfl⟩⟩
  · exact ⟨eliminatorComputation_headed, fun {_ _ _} step =>
      eliminatorComputation_spine (J := J) (role s (path_mem s)) step,
      eliminatorComputation_deterministic⟩
  · exact ⟨(fun {_ _ _} h => nomatch h), (fun {_ _ _} h => nomatch h), fun {_ _ _ _} h => nomatch h⟩
  · have induct : roles s b.name = .inductive b.ctors := role s (head_mem s hb)
    exact ⟨iotaComputation_headed,
      fun {_ _ _} step => IotaStep.spine induct (rec := b.elim) (role s (elim_mem s hb)) (constructors s) step,
      fun {_ _ _ _} h h' => IotaStep.deterministic induct (constructors s) h h'⟩
  · exact ⟨(fun {_ _ _} h => nomatch h), (fun {_ _ _} h => nomatch h), fun {_ _ _ _} h => nomatch h⟩

/-- At a declared head only its own computation participates. -/
theorem root_entry {n : ℕ} {xs : List (Tm Tower.Head n)} {z : Tm Tower.Head n}
    (mem : (k,e) ∈ entries s) :
    (rules s).computation.step (appSpine (.const k) xs) z ↔ e.root.step (appSpine (.const k) xs) z := by
  refine ⟨?_,running s mem⟩
  intro step
  obtain ⟨p,h,act⟩ := RootComputation.unionAll_step (cs := computations s) step
  obtain ⟨⟨name,a⟩,inside,rfl⟩ := List.mem_map.mp h
  obtain ⟨_,eq⟩ := (components s inside).1 act
  obtain ⟨rfl,_⟩ := appSpine_const_injective eq
  have same := (find s.distinct inside).symm.trans (find s.distinct mem)
  obtain rfl := Option.some.inj same
  exact act

/-- On any previously declared head, even a new argument containing
later names cannot enable a new root rule. -/
theorem old_root {t : Library l} (inc : s.blocks ⊆ t.blocks)
    {n : ℕ} {xs : List (Tm Tower.Head n)} {z : Tm Tower.Head n} (mem : (k,e) ∈ entries s) :
    (rules t).computation.step (appSpine (.const k) xs) z ↔
      (rules s).computation.step (appSpine (.const k) xs) z :=
  (root_entry t (included_entries s inc mem)).trans (root_entry s mem).symm

theorem shape : RootShape (rules s) (roles s) := by
  have all : ∀ p ∈ computations s,
      HeadedBy p.1 p.2 ∧ SpineShaped (roles s) p.2 ∧ Deterministic p.2 := by
    intro p mem
    obtain ⟨⟨k,e⟩,h,rfl⟩ := List.mem_map.mp mem
    exact components s h
  have nd : ((computations s).map Prod.fst).Nodup := by
    simp only [computations, rootsOf, List.map_map, Function.comp_def]
    exact s.distinct
  exact ⟨fun step => RootComputation.unionAll_spine (cs := computations s)
      (fun p h => (all p h).2.1) step,
    fun h h' => RootComputation.unionAll_deterministic nd (fun p m => (all p m).1)
      (fun p m => (all p m).2.2) h' h⟩

def settingAt (E : GenericEquality Tower.Head) : Setting Tower.Head ℕ where
  R := rules s
  roles := roles s
  E := E
  levels := { TowerModel.levels (L := ℕ) (fun _ => 0) with }
  shape := shape s
  constructors := constructors s

def setting : Setting Tower.Head ℕ := settingAt s (declarative (rules s))

theorem laws : (setting s).E.Laws (rules s) (roles s) :=
  declarative_laws (roles s) (setting s).levels

section Formation

open TelescopeAbstraction (closeType)
variable {R : Rules Tower.Head} {n : ℕ} {Γ : Ctx Tower.Head n}
    {A : Tm Tower.Head n} {B : Tm Tower.Head (n+1)}

private def Sorted (R : Rules Tower.Head) {n : ℕ} (Γ : Ctx Tower.Head n) (t : Tm Tower.Head n) :=
  ∃ i, Typed R Γ t (.head (.sort i))

private theorem Sorted.isType (tw : RulesSub Tower.rules R) (t : Sorted R Γ A) : IsType R Γ A := by
  obtain ⟨i,typed⟩ := t
  exact ⟨_,tw.isUniverse (.sort i),typed⟩

private theorem Sorted.pi (tw : RulesSub Tower.rules R)
    (dom : Sorted R Γ A) (body : Sorted R (.snoc Γ A) B) : Sorted R Γ (.pi A B) := by
  obtain ⟨i,a⟩ := dom
  obtain ⟨j,d⟩ := body
  exact ⟨_,.piForm a (tw.isUniverse (.sort i)) d (tw.isUniverse (.sort j))
    (tw.join (.sorts i j))⟩

private theorem close (tw : RulesSub Tower.rules R) (entry : (i : ℕ) → Tm Tower.Head i) :
    ∀ (k : ℕ) {C : Tm Tower.Head k},
      (∀ j < k, Sorted R (ofEntries entry j) (entry j)) →
      Sorted R (ofEntries entry k) C → Sorted R .nil (closeType (ofEntries entry k) C)
  | 0, _, _, h => h
  | k+1, _, domains, h => close tw entry k
      (fun j hj => domains j (Nat.lt_succ_of_lt hj))
      (Sorted.pi tw (domains k (Nat.lt_succ_self _)) h)

private theorem typeAt (tw : RulesSub Tower.rules R)
    (known : R.constantType b.name = some b.head.type) :
    Typed R Γ (.const b.name) (.head (.sort b.universeLevel)) :=
  .const known (.headType (tw.headTyping (.sort b.universeLevel))) (tw.isUniverse (.sort _))

private theorem fieldAt (tw : RulesSub Tower.rules R)
    (known : R.constantType b.name = some b.head.type)
    (small : Fields R b) (row : (k,fs) ∈ b.ctors) {f : Field Tower.Head} (mem : f ∈ fs) :
    Sorted R Γ (liftClosed (f.type b.name)) := by
  cases f with
  | recursive => exact ⟨_,typeAt tw known⟩
  | closed F => exact ⟨_, Typed.liftClosed (small row mem)⟩

private theorem constructorAt (tw : RulesSub Tower.rules R)
    (known : R.constantType b.name = some b.head.type)
    (small : Fields R b) (row : (k,fs) ∈ b.ctors) :
    IsType R .nil (ctorType b.name fs) := by
  apply Sorted.isType tw
  refine close tw (ctorEntry b.name fs) fs.length ?_ ⟨_,typeAt tw known⟩
  intro j hj
  rw [ctorEntry_eq hj]
  exact fieldAt tw known small row (List.getElem_mem ..)

private theorem hypotheses (tw : RulesSub Tower.rules R) {p target : Tm Tower.Head n}
    (motive : Typed R Γ p (.pi (.const b.name) (.head (.sort b.motive))))
    (endpt : Typed R Γ target (.const b.name)) :
    ∀ (rs : List (Tm Tower.Head n)), (∀ r ∈ rs, Typed R Γ r (.const b.name)) →
      ∀ {m} {Δ : Ctx Tower.Head m} {σ : Sub Tower.Head n m}, SubstMor R Γ Δ σ →
        Sorted R Δ (caseHypsSub p target σ rs)
  | [], _, _, _, _, mor =>
    ⟨_,.appElim (motive.substitute mor) (endpt.substitute mor)⟩
  | r :: rs, typed, _, _, _, mor => by
    have arg := typed r (List.mem_cons_self ..)
    exact Sorted.pi tw ⟨_,.appElim (motive.substitute mor) (arg.substitute mor)⟩
      (hypotheses tw motive endpt rs (fun x mem => typed x (List.mem_cons_of_mem _ mem))
        (SubstMor.wk mor _))

private theorem methods (tw : RulesSub Tower.rules R)
    (known : R.constantType b.name = some b.head.type)
    (small : Fields R b) (row : (k,fs) ∈ b.ctors)
    (ctor : ∀ {m} {Δ : Ctx Tower.Head m}, Typed R Δ (.const k) (liftClosed (ctorType b.name fs))) :
    ∀ (rest : List (Field Tower.Head)) {m} {Δ : Ctx Tower.Head m}
      {p : Tm Tower.Head m} {done : List (Field Tower.Head)} {xs rs : List (Tm Tower.Head m)},
      Typed R Δ p (.pi (.const b.name) (.head (.sort b.motive))) →
      fs = done ++ rest →
      List.Forall₂ (fun f x => Typed R Δ x (liftClosed (Field.type b.name f))) done xs →
      rs = recArgs done xs → Sorted R Δ (caseFields b.name k rest p xs rs)
  | [], _, _, _, done, _, _, motive, eq, typed, rfl => by
    rw [List.append_nil] at eq
    subst done
    exact hypotheses tw motive (ctorApp_typed ctor typed) _ (recArgs_typed typed)
      (σ := ids) (fun i => by rw [subst_ids]; exact .var i)
  | f :: rest, m, Δ, p, done, xs, rs, motive, eq, typed, child => by
    have mem : f ∈ fs := eq.symm ▸ List.mem_append_right _ (List.mem_cons_self ..)
    let A : Tm Tower.Head m := liftClosed (f.type b.name)
    have extended : List.Forall₂
        (fun g x => Typed R (.snoc Δ A) x (liftClosed (Field.type b.name g)))
        (done ++ [f]) (xs.map (rename wk) ++ [.var 0]) := by
      refine List.rel_append (forall₂_fields_weaken typed) (.cons ?_ .nil)
      have var := Derivable.var (R := R) (Γ := .snoc Δ A) 0
      rw [Ctx.lookup_snoc_zero] at var
      unfold A at var
      rwa [rename_liftClosed] at var
    have split : fs = (done ++ [f]) ++ rest := by rw [eq, List.append_assoc]; rfl
    have children : rs.map (rename wk) ++ recArgs [f] [.var 0] =
        recArgs (done ++ [f]) (xs.map (rename wk) ++ [.var 0]) := by
      rw [recArgs_snoc done _ f _ (by rw [List.length_map, typed.length_eq]), child, rename_recArgs]
    have tail := methods tw known small row ctor rest (Typed.weaken motive) split extended children
    have built := Sorted.pi tw (fieldAt tw known small row mem) tail
    cases f with
    | recursive => exact built
    | closed F =>
      simp only [recArgs, List.append_nil] at built
      exact built

private def recEntryOf (b : Block) := recEntry b.name (.sort b.motive) b.ctors

private theorem motiveAt (b : Block) (j : ℕ) :
    Typed R (ofEntries (recEntryOf b) (j+1)) (.var (Fin.last j))
      (.pi (.const b.name) (.head (.sort b.motive))) := by
  induction j with
  | zero => exact .var 0
  | succ j ih => exact Typed.weaken ih

private theorem recursorAt (tw : RulesSub Tower.rules R)
    (known : R.constantType b.name = some b.head.type)
    (ctors : ∀ {k fs}, (k,fs) ∈ b.ctors → R.constantType k = some (ctorType b.name fs))
    (small : Fields R b) : IsType R .nil b.method.type := by
  apply Sorted.isType tw
  refine close tw (recEntryOf b) (b.ctors.length+2) (C := recBody b.ctors.length) ?_ ?_
  · intro j hj
    cases j with
    | zero =>
      exact Sorted.pi tw ⟨_,typeAt tw known⟩ ⟨_,.headType (tw.headTyping (.sort _))⟩
    | succ j =>
      by_cases hj' : j < b.ctors.length
      · obtain ⟨k,fs,eq⟩ : ∃ k fs, b.ctors[j]? = some (k,fs) := by
          rw [List.getElem?_eq_getElem hj']
          exact ⟨_,_,rfl⟩
        have row := List.mem_of_getElem? eq
        obtain ⟨_,hu,ty⟩ := constructorAt tw known small row
        have ctor : ∀ {i} {Δ : Ctx Tower.Head i},
            Typed R Δ (.const k) (liftClosed (ctorType b.name fs)) :=
          fun {_ _} => .const (ctors row) ty hu
        unfold recEntryOf
        rw [recEntry_method _ _ _ eq]
        exact methods tw known small row ctor fs (done := []) (motiveAt b j) rfl .nil rfl
      · have : j = b.ctors.length := by omega
        subst j
        unfold recEntryOf
        rw [recEntry_scrutinee]
        exact ⟨_,typeAt tw known⟩
  · have scrutinee : Typed R (ofEntries (recEntryOf b) (b.ctors.length+2))
        (.var 0) (.const b.name) := by
      change Typed R (.snoc (ofEntries (recEntryOf b) (b.ctors.length+1))
        (recEntryOf b (b.ctors.length+1))) (.var 0) (.const b.name)
      simp only [recEntryOf, recEntry_scrutinee]
      exact .var 0
    exact ⟨_,.appElim (motiveAt b (b.ctors.length+1)) scrutinee⟩

end Formation

/-- Constructor and recursor formation follow from the previous
signature, payloads and name freshness. The current head occurs in
recursive fields only, never in the checked signature for payloads. -/
theorem introduce (E : GenericEquality Tower.Head) {past : Table}
    (hb : b ∈ s.blocks) (part : (past ++ b.entries).Sublist (entries s))
    (previous : AllSemantic (settingAt s E) (snapshot past))
    (small : Fields (snapshot past) b) :
    DeclaresInductive (settingAt s E) (snapshot past) (snapshot (b.first past))
      (snapshot (b.second past)) b.name (.sort b.universeLevel) b.ctors b.elim (.sort b.motive) := by
  have two := (b.prefixes past).trans part
  have one : (b.first past).Sublist (entries s) := by
    unfold Block.second at two
    exact (List.sublist_append_left _ _).trans two
  have before := (List.sublist_append_left past [(b.name,b.head)]).trans one
  have nd₁ := s.distinct.sublist (one.map Prod.fst)
  have nd₂ := s.distinct.sublist (two.map Prod.fst)
  have first : RulesSub (snapshot past) (snapshot (b.first past)) :=
    snapshot_sub nd₁ (List.sublist_append_left _ _).subset
  have second : RulesSub (snapshot (b.first past)) (snapshot (b.second past)) :=
    snapshot_sub nd₂ (List.sublist_append_left _ _).subset
  have type₁ : (snapshot (b.first past)).constantType b.name = some b.head.type :=
    snapshot_declared nd₁ (List.mem_append_right _ (List.mem_cons_self ..))
  have ctors₂ : ∀ {k fs}, (k,fs) ∈ b.ctors →
      (snapshot (b.second past)).constantType k = some (ctorType b.name fs) := by
    intro k fs row
    exact snapshot_declared (e := b.intro fs) nd₂
      (List.mem_append_right _ (List.mem_map.mpr ⟨(k,fs),row,rfl⟩))
  refine {
    role := role s (head_mem s hb)
    recRole := role s (elim_mem s hb)
    hu := .sort _
    hv := .sort _
    sub₀ := snapshot_sub s.distinct before.subset
    sub₁ := snapshot_sub s.distinct one.subset
    sub₂ := snapshot_sub s.distinct two.subset
    semantic₀ := previous
    stage₁ := ?_
    stage₂ := ?_
    declared := declared s (head_mem s hb)
    ctorDeclared := fun m => declared s (ctor_mem s hb m)
    recDeclared := declared s (elim_mem s hb)
    fieldTyped := fun m f => small m f
    ctorTyped := fun m => constructorAt (RulesSub.constantFree (snapshot (b.first past)))
      type₁ (small.mono first) m
    recTyped := recursorAt (RulesSub.constantFree (snapshot (b.second past)))
      (second.constantType type₁) ctors₂ (small.mono (first.trans second))
    iota := fun a c d e => running s (elim_mem s hb) ⟨_,_,_,_,_,_,_,a,c,d,e,rfl,rfl⟩ }
  · intro name type known
    obtain ⟨a,mem,rfl⟩ := snapshot_lookup known
    rcases List.mem_append.mp mem with old | new
    · exact .inl (snapshot_declared (s.distinct.sublist (before.map Prod.fst)) old)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp new)
      exact .inr ⟨rfl,rfl⟩
  · intro name type known
    obtain ⟨a,mem,rfl⟩ := snapshot_lookup known
    rcases List.mem_append.mp mem with old | new
    · exact .inl (snapshot_declared nd₁ old)
    · obtain ⟨⟨k,fs⟩,row,eq⟩ := List.mem_map.mp new
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact .inr ⟨fs,row,rfl⟩

theorem identity (E : GenericEquality Tower.Head) :
    DeclaresEliminator (settingAt s E) J (.sort l.carrier) (.sort l.motive) where
  role := role s (path_mem s)
  declared := declared s (path_mem s)
  rule := fun {_ a x f d y z} => running s (path_mem s) ⟨a,x,f,d,y,z,rfl,rfl⟩
  hu := .sort _
  hv := .sort _
  typed := (TowerEliminatorModel.declares J l.carrier l.motive (fun _ => 0)).typed

/-- The semantics of every prefix is established inside the final
model. In particular extending the library needs no assumption that a
logical relation transports automatically between different signatures. -/
theorem installed {E : GenericEquality Tower.Head} (model : E.Laws (rules s) (roles s))
    {bs : List Block} (order : Ordered l bs) (included : bs ⊆ s.blocks)
    (part : (table l bs).Sublist (entries s)) :
    AllSemantic (settingAt s E) (snapshot (table l bs)) ∧
    ∀ b ∈ bs, ∃ past : Table,
      DeclaresInductive (settingAt s E) (snapshot past) (snapshot (b.first past))
        (snapshot (b.second past)) b.name (.sort b.universeLevel) b.ctors b.elim (.sort b.motive) := by
  induction order with
  | start =>
    refine ⟨?_, by simp⟩
    intro name type known
    obtain ⟨a,mem,rfl⟩ := snapshot_lookup known
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact (identity s E).semantic model
  | @extend bs b _ small ih =>
    rw [table_extend] at part ⊢
    have old := (List.sublist_append_left _ _).trans part
    obtain ⟨prior,earlier⟩ := ih (fun _ m => included (List.mem_append_left _ m)) old
    have hb := included (List.mem_append_right bs (List.mem_singleton_self b))
    have step := introduce s E hb part prior small
    constructor
    · intro name type known
      obtain ⟨a,mem,rfl⟩ := snapshot_lookup known
      rcases List.mem_append.mp mem with before | added
      · exact prior (snapshot_declared (s.distinct.sublist (old.map Prod.fst)) before)
      simp only [Block.entries,List.mem_cons, Prod.mk.injEq, List.mem_map, Prod.exists] at added
      rcases added with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨k,fs,row,rfl,rfl⟩
      · exact step.type_semantic model
      · exact step.rec_semantic model
      · exact step.ctor_semantic model row
    · intro x mem
      rcases List.mem_append.mp mem with m | m
      · exact earlier x m
      · obtain rfl := List.mem_singleton.mp m
        exact ⟨_,step⟩

theorem data (h : b ∈ s.blocks) :
    ∃ past : Table, DeclaresInductive (setting s) (snapshot past) (snapshot (b.first past))
      (snapshot (b.second past)) b.name (.sort b.universeLevel) b.ctors b.elim (.sort b.motive) :=
  (installed s (laws s) s.ordered (fun _ m => m) (.refl _)).2 b h

theorem recursor (h : b ∈ s.blocks) :
    DeclaresRecursor (setting s) b.name b.ctors b.elim (.sort b.motive) := by
  obtain ⟨_,d⟩ := data s h
  exact d.toRecursor

theorem constant_mem {name : DeclName} {type : Tm Tower.Head 0}
    (h : (rules s).constantType name = some type) :
    ∃ e, (name,e) ∈ entries s ∧ e.type = type := snapshot_lookup h

theorem formed : DeclaredTypesFormed (rules s) := by
  intro name type known
  obtain ⟨a,mem,rfl⟩ := constant_mem s known
  rcases (member_iff s).mp mem with ⟨_,rfl⟩ | ⟨b,hb,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,row,rfl⟩⟩
  · obtain ⟨_,hu,ty⟩ := (identity s (setting s).E).typed
    exact ⟨_,hu,Derivable.mono (RulesSub.constantFree _) ty⟩
  · exact ⟨_,.sort _,.headType (.sort _)⟩
  · exact (recursor s hb).recTyped
  · obtain ⟨_,decl⟩ := data s hb
    obtain ⟨_,hu,ty⟩ := decl.ctorTyped row
    exact ⟨_,hu,Derivable.mono decl.sub₁ ty⟩

theorem constantsAt {E : GenericEquality Tower.Head} (model : E.Laws (rules s) (roles s)) :
    SemanticConstants (settingAt s E) :=
  AllSemantic.semanticConstantsOf (installed s model s.ordered (fun _ m => m) (.refl _)).1

theorem constants : SemanticConstants (setting s) := constantsAt s (laws s)

theorem facts : FormFacts (rules s) (roles s) :=
  .ofSemantic (S := setting s) (laws s) (constants s)

theorem roots : RootPreserving (rules s) := by
  intro n Γ x y A wf step typed
  obtain ⟨p,mem,step⟩ := RootComputation.unionAll_step (cs := computations s) step
  obtain ⟨⟨name,a⟩,h,rfl⟩ := List.mem_map.mp mem
  change a.root.step x y at step
  rcases (member_iff s).mp h with ⟨_,rfl⟩ | ⟨b,hb,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩⟩
  · obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := step
    exact (identity s (setting s).E).rule_preserves (S := setting s)
      (facts s) (RulesSub.refl _) wf typed
  · contradiction
  · exact (recursor s hb).step_preserves (S := setting s)
      (facts s) (RulesSub.refl _) wf step typed
  · contradiction

theorem heads : HeadPreserving (rules s) := TowerModel.heads_of_level_policy rfl rfl rfl

theorem algebra : CumulativeAlgebra (rules s) := { TowerModel.algebra (L := ℕ) with }

theorem complete : AlgorithmicComplete (rules s) (roles s) :=
  AlgorithmicComplete.ofSemantic (S := setting s) (laws s) (constants s)
    (roots s) (heads s) (algebra s) (constantsAt s (algorithmicSetting_laws
      (S := setting s) (laws s) (constants s) (roots s) (heads s) (algebra s)))

theorem no_rigid : ClosedIdentity.NoRigid (rules s) (roles s) := by
  intro name type known rigid
  obtain ⟨a,mem,_⟩ := constant_mem s known
  rw [role s mem] at rigid
  rcases (member_iff s).mp mem with ⟨_,rfl⟩ | ⟨b,_,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩⟩ <;> contradiction

theorem identity_iff {A a z : Tm Tower.Head 0} :
    (∃ p, Typed (rules s) .nil p (.id A a z)) ↔ Equal (rules s) .nil a z A :=
  ClosedIdentity.inhabited_iff (S := setting s) (laws s) (constants s) (no_rigid s)

theorem algorithm_iff {n : ℕ} {Γ : Ctx Tower.Head n} {a z A : Tm Tower.Head n}
    (wf : CtxFormed (rules s) Γ) (left : Typed (rules s) Γ a A) (right : Typed (rules s) Γ z A) :
    Algorithm (rules s) (.compare Γ a z A) ↔ Equal (rules s) Γ a z A :=
  algorithm_iff_equal (S := setting s) (facts s) (roots s) (heads s) (algebra s)
    (complete s) wf left right

section Stability

variable {p : DeclName → Prop} {n : ℕ}

private theorem spine (f : Tm Tower.Head n) (xs : List (Tm Tower.Head n)) :
    UsesOnly p (appSpine f xs) ↔ UsesOnly p f ∧ ∀ x ∈ xs, UsesOnly p x := by
  induction xs generalizing f with
  | nil => simp
  | cons x xs ih =>
    rw [appSpine_cons,ih,UsesOnly.app]
    simp [and_assoc]

/-- Every name appearing after a contraction was present before it.
In particular, the recursive calls use the original eliminator. -/
theorem root_names {x y : Tm Tower.Head n}
    (act : (rules s).computation.step x y) (inside : UsesOnly p x) : UsesOnly p y := by
  obtain ⟨entry,mem,step⟩ := RootComputation.unionAll_step (cs := computations s) act
  obtain ⟨⟨c,a⟩,h,rfl⟩ := List.mem_map.mp mem
  change a.root.step x y at step
  rcases (member_iff s).mp h with ⟨_,rfl⟩ | ⟨b,_,⟨_,rfl⟩|⟨_,rfl⟩|⟨_,_,rfl⟩⟩
  · obtain ⟨_,_,_,_,_,_,rfl,rfl⟩ := step
    exact ((spine ..).mp inside).2 y (by simp)
  · contradiction
  · obtain ⟨m,methods,i,k,fs,args,body,_,_,_,method,rfl,rfl⟩ := step
    unfold recApp at inside
    obtain ⟨rec,all⟩ := (spine ..).mp inside
    have target := all (appSpine (.const k) args) (by simp)
    have children := ((spine ..).mp target).2
    have init : ∀ t ∈ m :: methods, UsesOnly p t :=
      fun t h => all t (List.mem_append_left _ h)
    refine (spine ..).mpr ⟨init body (List.mem_cons_of_mem _ (List.mem_of_getElem? method)),?_⟩
    intro term mem
    rcases List.mem_append.mp mem with raw | nested
    · exact children term raw
    obtain ⟨child,mbr,rfl⟩ := List.mem_map.mp nested
    refine (spine ..).mpr ⟨rec,?_⟩
    intro a ha
    rcases List.mem_append.mp ha with common | last
    · exact init a common
    obtain rfl := List.mem_singleton.mp last
    exact children _ (recArgs_subset _ _ _ mbr)
  · contradiction

/-- Two libraries can revise unrelated declarations. On the chosen
names we require the same entries and closure under their type dependencies. -/
def Shared (t : Library l) (p : DeclName → Prop) : Prop :=
  ∀ k, p k → ∃ e, (k,e) ∈ entries s ∧ (k,e) ∈ entries t ∧ UsesOnly p e.type

theorem on_shared {t : Library l} (common : Shared s t p) :
    LocalAgreement (rules s) (rules t) p where
  headTyping := rfl
  isUniverse := rfl
  headEq := rfl
  join := rfl
  cumulative := rfl
  lookup k hk := by
    obtain ⟨_,past,now,_⟩ := common k hk
    exact (declared s past).trans (declared t now).symm
  declared := by
    intro k A hk eq
    obtain ⟨_,past,_,uses⟩ := common k hk
    obtain rfl := Option.some.inj (eq.symm.trans (declared s past))
    exact uses
  root := by
    intro m x y old
    have pass {u v : Library l}
        (same : ∀ c, p c → ∃ a, (c,a) ∈ entries u ∧ (c,a) ∈ entries v)
        (act : (rules u).computation.step x y) : (rules v).computation.step x y := by
      obtain ⟨c,_,_,args,_,rfl,_⟩ := (shape u).spine act
      obtain ⟨a,left,right⟩ := same c (UsesOnly.const.mp ((spine ..).mp old).1)
      exact running v right ((root_entry u left).mp act)
    constructor
    · exact pass fun c hc => by
        obtain ⟨a,l,r,_⟩ := common c hc
        exact ⟨a,l,r⟩
    · exact pass fun c hc => by
        obtain ⟨a,l,r,_⟩ := common c hc
        exact ⟨a,r,l⟩
  stays := fun old act => root_names s act old

def known (k : DeclName) := ((rules s).constantType k).isSome

theorem on_extension {t : Library l} (inc : s.blocks ⊆ t.blocks) :
    LocalAgreement (rules s) (rules t) (fun k => known s k) := by
  apply on_shared
  intro k hk
  obtain ⟨A,d⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨_,_,ty⟩ := formed s d
  obtain ⟨e,mem,rfl⟩ := constant_mem s d
  exact ⟨e,mem,included_entries s inc mem,UsesOnly.typed ty⟩

theorem extend_context {t : Library l} (inc : s.blocks ⊆ t.blocks) {Γ : Ctx Tower.Head n}
    (wf : CtxFormed (rules s) Γ) : CtxFormed (rules t) Γ := by
  induction wf with
  | nil => exact .nil
  | snoc _ h ih =>
    obtain ⟨i,hi,dom⟩ := h
    exact .snoc ih ⟨i,hi,Derivable.mono (extension s inc) dom⟩

/-- An old typed equation cannot turn from false to true, even if a
proof in the enlarged signature is allowed to mention new constants. -/
theorem equal_iff {t : Library l} (inc : s.blocks ⊆ t.blocks)
    {Γ : Ctx Tower.Head n} {a z A : Tm Tower.Head n} (wf : CtxFormed (rules s) Γ)
    (left : Typed (rules s) Γ a A) (right : Typed (rules s) Γ z A) :
    Equal (rules s) Γ a z A ↔ Equal (rules t) Γ a z A := by
  obtain ⟨_,_,formedA⟩ := Typed.isType (S := setting s) left wf
  rw [← algorithm_iff s wf left right,
      ← algorithm_iff t (extend_context s inc wf) (Derivable.mono (extension s inc) left)
        (Derivable.mono (extension s inc) right)]
  exact (on_extension s inc).compare_iff (ContextUses.formed wf)
    (UsesOnly.typed left) (UsesOnly.typed right) (UsesOnly.typed formedA)

theorem identity_stable {t : Library l} (inc : s.blocks ⊆ t.blocks)
    {a z A : Tm Tower.Head 0}
    (left : Typed (rules s) .nil a A) (right : Typed (rules s) .nil z A) :
    (∃ p, Typed (rules s) .nil p (.id A a z)) ↔
      ∃ q, Typed (rules t) .nil q (.id A a z) := by
  rw [identity_iff,identity_iff]
  exact equal_iff s inc .nil left right

/-- The comparison and subtyping premises here contain no assumed
derivations of typing or equality. -/
theorem checker_iff {Γ : Ctx Tower.Head n} {a A : Tm Tower.Head n}
    (fragment : Bidirectional .check a) (wf : CtxFormed (rules s) Γ) (typeA : IsType (rules s) Γ A) :
    CheckingAlgorithm (rules s) .check Γ a A ↔ Typed (rules s) Γ a A :=
  CheckingAlgorithm.iff_typed (S := setting s) (facts s) (algebra s)
    (by intro h u v left right; cases left <;> cases right <;> rfl)
    (roots s) (heads s) (complete s) (formed s) fragment wf typeA

/-- A revised library can change unrelated types, constructors and
recursors. For a common context and a common formed expected type, a
bidirectional check uses only the entries reached by the source. -/
theorem shared_typing {t : Library l} (common : Shared s t p)
    {Γ : Ctx Tower.Head n} {a A : Tm Tower.Head n}
    (wf : CtxFormed (rules s) Γ) (wf' : CtxFormed (rules t) Γ)
    (typeA : IsType (rules s) Γ A) (typeA' : IsType (rules t) Γ A)
    (fragment : Bidirectional .check a)
    (ctx : ContextUses p Γ) (src : UsesOnly p a) (target : UsesOnly p A) :
    Typed (rules s) Γ a A ↔ Typed (rules t) Γ a A :=
  (checker_iff s fragment wf typeA).symm.trans
    (((on_shared s common).check_iff ctx src target).trans (checker_iff t fragment wf' typeA'))

/-- For an extension, the previous expected type need not be known to
be a type. Any formation derived after the extension would already
check at the old universe. Neither the term nor its type needs to have
passed the old checker. -/
theorem typing_stable {t : Library l} (inc : s.blocks ⊆ t.blocks)
    {Γ : Ctx Tower.Head n} {a A : Tm Tower.Head n} (wf : CtxFormed (rules s) Γ)
    (frag : Bidirectional .check a) (typeFrag : Bidirectional .check A)
    (src : UsesOnly (fun k => known s k) a) (target : UsesOnly (fun k => known s k) A) :
    Typed (rules s) Γ a A ↔ Typed (rules t) Γ a A := by
  refine ⟨Derivable.mono (extension s inc),fun yes => ?_⟩
  have ctx := ContextUses.formed wf
  have same := on_extension s inc
  have wf' := extend_context s inc wf
  have formedA := Typed.isType (S := setting t) yes wf'
  obtain ⟨u,hu,ty⟩ := formedA
  have oldU : IsType (rules s) Γ (.head u) := IsType.head_of_universe (S := setting s) hu
  have newU : IsType (rules t) Γ (.head u) := IsType.head_of_universe (S := setting t) hu
  have oldA := (checker_iff s typeFrag wf oldU).mp
    ((same.check_iff ctx target (.head u)).mpr ((checker_iff t typeFrag wf' newU).mpr ty))
  exact (checker_iff s frag wf ⟨u,hu,oldA⟩).mp
    ((same.check_iff ctx src target).mpr ((checker_iff t frag wf' ⟨u,hu,ty⟩).mpr yes))

theorem equation_stable {t : Library l} (inc : s.blocks ⊆ t.blocks)
    {Γ : Ctx Tower.Head n} {a z A : Tm Tower.Head n} (wf : CtxFormed (rules s) Γ)
    (fa : Bidirectional .check a) (fz : Bidirectional .check z) (fA : Bidirectional .check A)
    (left : UsesOnly (fun k => known s k) a) (right : UsesOnly (fun k => known s k) z)
    (target : UsesOnly (fun k => known s k) A) :
    Equal (rules s) Γ a z A ↔ Equal (rules t) Γ a z A := by
  refine ⟨Derivable.mono (extension s inc),fun eq => ?_⟩
  obtain ⟨ta,tz⟩ := Equal.typed (S := setting t) eq (extend_context s inc wf)
  exact (equal_iff s inc wf ((typing_stable s inc wf fa fA left target).mpr ta)
    ((typing_stable s inc wf fz fA right target).mpr tz)).mpr eq

end Stability

/-- Distinct constructors in a block stay disjoint after adding
all the other blocks, even when both terms contain recursive calls. -/
theorem disjoint (h : b ∈ s.blocks) {k' : DeclName} {gs : List (Field Tower.Head)}
    (left : (k,fs) ∈ b.ctors) (right : (k',gs) ∈ b.ctors) (ne : k ≠ k')
    {xs ys : List (Tm Tower.Head 0)} {p : Tm Tower.Head 0} :
    ¬ Typed (rules s) .nil p
      (.id (.const b.name) (appSpine (.const k) xs) (appSpine (.const k') ys)) := by
  intro d
  exact Equal.ctor_discrimination (S := setting s) (laws s) (constants s) .nil
    (T := b.name) (ctors := b.ctors) (role s (head_mem s h)) left right ne
    ((identity_iff s).mp ⟨p,d⟩)


/-- The declarations before adding any extra families. -/
def naturals (l : Levels) : Block :=
  ⟨num,numRec,TowerNumbersModel.ctors,.const 0,l.number⟩

theorem natural_fields (l : Levels) {R : Rules Tower.Head} : Fields R (naturals l) := by
  intro k fs F row h
  simp only [naturals,TowerNumbersModel.ctors,List.mem_cons,Prod.mk.injEq,
    List.not_mem_nil,or_false] at row
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at h

def Library.numbers (l : Levels) : Library l where
  blocks := [naturals l]
  distinct := by
    change [J,num,numRec,zero,succ].Nodup
    decide
  ordered := .extend (bs := []) (b := naturals l) .start (natural_fields l)

def Library.extend (b : Block) (small : Fields (rules s) b)
    (fresh : ((entries s ++ b.entries).map Prod.fst).Nodup) : Library l where
  blocks := s.blocks ++ [b]
  distinct := by rw [table_extend]; exact fresh
  ordered := .extend s.ordered small

/-- Old computations and typings are still derivable in the extended
setting. In particular a use of one level of J cannot silently change
the level of a number recursion. -/
theorem extends_numbers (h : naturals l ∈ s.blocks) :
    RulesSub (NumbersWithIdentity.rules l) (rules s) where
  headTyping := id
  isUniverse := id
  join := id
  cumulative := id
  headEq := id
  computation := by
    intro n x y step
    rcases step with nat | j
    · exact running s (elim_mem s h) nat
    · exact running s (path_mem s) j
  constantType := by
    intro name type d
    change (if name = J then some _ else TowerNumbersModel.constantType _ _) = _ at d
    unfold TowerNumbersModel.constantType at d
    split at d
    · rename_i eq
      subst name
      cases d
      exact declared s (path_mem s)
    split at d
    · rename_i eq
      subst name
      cases d
      exact declared s (head_mem s h)
    split at d
    · rename_i eq
      subst name
      cases d
      exact declared s (ctor_mem s h TowerNumbersModel.mem_zero)
    split at d
    · rename_i eq
      subst name
      cases d
      exact declared s (ctor_mem s h TowerNumbersModel.mem_succ)
    split at d
    · rename_i eq
      subst name
      cases d
      exact declared s (elim_mem s h)
    contradiction

theorem consistency (h : naturals l ∈ s.blocks) {p : Tm Tower.Head 0} (i : LevelExpr ℕ) :
    ¬ Typed (rules s) .nil p (.pi (.head (.sort i)) (.var 0)) := by
  intro typed
  have empty : Typed (rules s) .nil NumbersWithIdentity.Examples.emptyId (.head (.sort i)) :=
    .cumul (Derivable.mono (extends_numbers s h) (NumbersWithIdentity.Examples.empty_formed l))
      (fun _ => Nat.zero_le _)
  exact disjoint s h TowerNumbersModel.mem_zero TowerNumbersModel.mem_succ
    TowerNumbersModel.zero_ne_succ (xs := []) (ys := [.const zero]) (.appElim typed empty)

/-- Inversion and reconstruction include every method domain in the
order fixed by the declaration. No evaluation of the major premise is
required for this equivalence. -/
theorem written_iff (h : b ∈ s.blocks) {n : ℕ} {Γ : Ctx Tower.Head n}
    (wf : CtxFormed (rules s) Γ) (σ : ATm.ASub Tower.Head (b.ctors.length+2) n)
    (T : Tm Tower.Head n) :
    let Θ := recTele b.name (.sort b.motive) b.ctors
    ATyped (rules s) Γ (writtenCall b.elim Θ σ) T ↔
      ASubstMor (rules s) Θ Γ σ ∧
      TypeLe (rules s) Γ (.app (σ (Fin.last (b.ctors.length+1))).erase (σ 0).erase) T := by
  intro Θ
  let C := recBody (Head := Tower.Head) b.ctors.length
  have decl := recursor s h
  constructor
  · intro typed
    have args := ATyped.writtenCall_inv (S := setting s) (facts s) wf Θ C decl.recDeclared typed
    have erased := typed.erase
    rw [erase_writtenCall b.elim Θ σ] at erased
    exact ⟨args,(Typed.telescope_inv (S := setting s) (facts s) wf Θ C decl.recDeclared erased).2.2⟩
  · rintro ⟨args,le⟩
    exact ATyped.subsume
      (ATyped.writtenCall_intro (C := C) args (ATyped.ofTyped decl.rec_typing)) le

theorem decidable_equality {n : ℕ} {Γ : Ctx Tower.Head n} {a z A : Tm Tower.Head n}
    (wf : CtxFormed (rules s) Γ) (left : Typed (rules s) Γ a A) (right : Typed (rules s) Γ z A) :
    Equal (rules s) Γ a z A ∨ ¬ Equal (rules s) Γ a z A :=
  Equal.decide (S := setting s) (facts s) (roots s) (heads s) (algebra s)
    (NumbersWithIdentity.decideHeads l) (complete s) wf left right

section Checking

variable {n : ℕ} {Γ : Ctx Tower.Head n} {a z A : Tm Tower.Head n}

theorem check_iff (fragment : Bidirectional .check a) (wf : CtxFormed (rules s) Γ) :
    Check (rules s) (roles s) Γ a A ↔ Typed (rules s) Γ a A :=
  Check.iff_typed (S := setting s) (facts s) (algebra s)
    (by intro h u v left right; cases left <;> cases right <;> rfl) fragment wf

/-- Conversion first checks both endpoints. In the reverse direction
their typings follow from equality itself. -/
theorem compare_iff (left : Bidirectional .check a) (right : Bidirectional .check z)
    (wf : CtxFormed (rules s) Γ) :
    (Check (rules s) (roles s) Γ a A ∧ Check (rules s) (roles s) Γ z A ∧
      Algorithm (rules s) (.compare Γ a z A)) ↔ Equal (rules s) Γ a z A := by
  rw [check_iff s left wf, check_iff s right wf]
  constructor
  · rintro ⟨ta,tz,eq⟩
    exact (algorithm_iff s wf ta tz).mp eq
  · intro eq
    obtain ⟨ta,tz⟩ := Equal.typed (S := setting s) eq wf
    exact ⟨ta,tz,(algorithm_iff s wf ta tz).mpr eq⟩

theorem checked_identity {a z A : Tm Tower.Head 0}
    (left : Bidirectional .check a) (right : Bidirectional .check z) :
    (Check (rules s) (roles s) .nil a A ∧ Check (rules s) (roles s) .nil z A ∧
      Algorithm (rules s) (.compare .nil a z A)) ↔
      ∃ p, Typed (rules s) .nil p (.id A a z) :=
  (compare_iff s left right .nil).trans (identity_iff s).symm

theorem iota (hb : b ∈ s.blocks) (wf : CtxFormed (rules s) Γ)
    (typed : Typed (rules s) Γ a A) (step : IotaStep b.elim b.ctors a z) :
    Typed (rules s) Γ z A ∧ Equal (rules s) Γ a z A := by
  have act := running s (elim_mem s hb) step
  have result := roots s wf act typed
  exact ⟨result,.root act typed result⟩

end Checking

/-! ## A dependent prefix of stored fields -/

namespace Prefix

open DependentFields

theorem level (i : LevelExpr ℕ) : SumLevel (rules s) (.sort i) := by
  refine ⟨.sort _, _, .sorts i i, ?_⟩
  intro v
  exact max_le le_rfl le_rfl

variable {m n : ℕ} {Δ : Ctx Tower.Head m} {Γ : Ctx Tower.Head (n+1)}
    {p g : Tm Tower.Head m} {σ τ : Sub Tower.Head (n+1) m}

theorem method_type (hb : b ∈ s.blocks) (row : (k,fs) ∈ b.ctors)
    (motive : Typed (rules s) Δ p (.pi (.const b.name) (.head (.sort b.motive)))) :
    IsType (rules s) Δ (caseType b.name k fs p) := by
  obtain ⟨_,d⟩ := data s hb
  have sm : Fields (rules s) b := by
    intro k fs F entry field
    exact Derivable.mono d.sub₀ (d.fieldTyped entry field)
  have tw : RulesSub Tower.rules (rules s) := RulesSub.constantFree (rules s)
  exact Sorted.isType tw (methods tw d.declared sm row
    (fun {_ _} => d.ctor_typing row) fs (done := []) motive rfl .nil rfl)

theorem adapt_method (hb : b ∈ s.blocks) (row : (k,.closed (code Γ) :: fs) ∈ b.ctors)
    (small : Small (rules s) (.sort b.universeLevel) Γ)
    (motive : Typed (rules s) Δ p (.pi (.const b.name) (.head (.sort b.motive))))
    (body : Typed (rules s) Δ g (branchType b.name k Γ fs p)) :
    Typed (rules s) Δ (adapt Γ g) (caseType b.name k (.closed (code Γ) :: fs) p) :=
  adapt_typed (level s _) small (B := branchBody b.name k fs p)
    (method_type s hb row motive) body

/-- A constructor over an arbitrarily dependent prefix followed by
independent data and direct children. -/
theorem introduce (hb : b ∈ s.blocks) (row : (k,.closed (code Γ) :: fs) ∈ b.ctors)
    (small : Small (rules s) (.sort b.universeLevel) Γ)
    (args : SubstMor (rules s) Γ Δ σ) {xs : List (Tm Tower.Head m)}
    (tail : List.Forall₂ (fun f x => Typed (rules s) Δ x (liftClosed (Field.type b.name f))) fs xs) :
    Typed (rules s) Δ (appSpine (.const k) (pack n σ :: xs)) (.const b.name) := by
  obtain ⟨_,d⟩ := data s hb
  exact ctorApp_typed (fun {_ _} => d.ctor_typing row)
    (.cons (pack_beta (level s _) small args).1 tail)

/-- An equality of constructed values reflects equality of every
dependent component in its own type. -/
theorem injective (hb : b ∈ s.blocks) (wf : CtxFormed (rules s) Δ)
    (row : (k,.closed (code Γ) :: fs) ∈ b.ctors)
    (small : Small (rules s) (.sort b.universeLevel) Γ)
    (left : SubstMor (rules s) Γ Δ σ) (right : SubstMor (rules s) Γ Δ τ)
    {xs ys : List (Tm Tower.Head m)}
    (same : Equal (rules s) Δ (appSpine (.const k) (pack n σ :: xs))
      (appSpine (.const k) (pack n τ :: ys)) (.const b.name)) :
    SubstEq (rules s) Γ Δ σ τ ∧ FieldsEqual (rules s) Δ b.name fs xs ys := by
  have members := Equal.ctor_injective (S := setting s) (laws s) (constants s) wf
    (role s (head_mem s hb)) row row same
  cases members.2.2 with
  | cons h t => exact ⟨(pack_iff (level s _) small left right).mp h,t⟩

/-- A family eliminator runs the original curried method on the
original fields and then the recursive calls, at its dependent motive.
Only the prefix representation changes, and no new root rule is added. -/
theorem compute (hb : b ∈ s.blocks) (wf : CtxFormed (rules s) Δ)
    {ms : List (Tm Tower.Head m)} {i : ℕ}
    (motive : Typed (rules s) Δ p (.pi (.const b.name) (.head (.sort b.motive))))
    (branches : List.Forall₂ (fun c mt => Typed (rules s) Δ mt (caseType b.name c.1 c.2 p))
      b.ctors ms)
    (which : b.ctors[i]? = some (k,.closed (code Γ) :: fs))
    (small : Small (rules s) (.sort b.universeLevel) Γ)
    (body : Typed (rules s) Δ g (branchType b.name k Γ fs p))
    (method : ms[i]? = some (adapt Γ g))
    (args : SubstMor (rules s) Γ Δ σ) {xs : List (Tm Tower.Head m)}
    (tail : List.Forall₂ (fun f x => Typed (rules s) Δ x (liftClosed (Field.type b.name f))) fs xs) :
    let subject := appSpine (.const k) (pack n σ :: xs)
    let call := recApp b.elim (p :: ms)
    let result := appSpine g (telescopeArgs Γ σ ++ xs ++ (recArgs fs xs).map call)
    Typed (rules s) Δ (call subject) (.app p subject) ∧
      Equal (rules s) Δ (call subject) result (.app p subject) := by
  intro subject call result
  have row := List.mem_of_getElem? which
  have scrut := introduce s hb row small args tail
  have run : ∀ {x}, Typed (rules s) Δ x (.const b.name) → Typed (rules s) Δ (call x) (.app p x) :=
    fun {_} ok => recApp_typed (fun {_ _} => (recursor s hb).rec_typing) motive branches ok
  have step : IotaStep b.elim b.ctors (call subject)
      (appSpine (adapt Γ g) (pack n σ :: xs ++ (recArgs fs xs).map call)) :=
    ⟨p,ms,i,k,_,pack n σ :: xs,_,branches.length_eq.symm,which,
      by simp [tail.length_eq],method,rfl,rfl⟩
  refine ⟨run scrut,.trans (iota s hb wf (run scrut) step).2 ?_⟩
  exact branch_beta (level s _) small (method_type s hb row motive)
    body args tail (recCalls_typed run tail)

theorem applied_recursor (hb : b ∈ s.blocks) {ms : List (Tm Tower.Head m)}
    (motive : Typed (rules s) Δ p (.pi (.const b.name) (.head (.sort b.motive))))
    (branches : List.Forall₂ (fun c mt => Typed (rules s) Δ mt (caseType b.name c.1 c.2 p))
      b.ctors ms) :
    Typed (rules s) Δ (appSpine (.const b.elim) (p :: ms))
      (.pi (.const b.name) (.app (rename wk p) (.var 0))) := by
  have count := branches.length_eq
  have pre := substMor_recPrefix motive branches b.ctors.length (Nat.le_refl _)
  rw [List.take_of_length_le count.ge] at pre
  have fn := (recursor s hb).prefix_typing pre
  have first : argsSub (b.ctors.length+1) (p::ms) (Fin.last b.ctors.length) = p := by
    change (p::ms).getD (b.ctors.length + 1 - 1 - b.ctors.length) _ = _
    rw [show b.ctors.length + 1 - 1 - b.ctors.length = 0 by omega]
    rfl
  rw [first,recHead,applyClosed_eq_appSpine] at fn
  unfold recPrefix at fn
  rwa [telescopeArgs_argsSub _ _ _ (by simp [count])] at fn

/-- At the public constructor, the induction equation uses the original
arguments twice, in the subject and in the method. The equality is
typed at the motive on the original subject, even when that motive
examines the reconstructed fields. -/
theorem compute_source (hb : b ∈ s.blocks) (wf : CtxFormed (rules s) Δ)
    {ms : List (Tm Tower.Head m)} {i : ℕ}
    (motive : Typed (rules s) Δ p (.pi (.const b.name) (.head (.sort b.motive))))
    (branches : List.Forall₂ (fun c mt => Typed (rules s) Δ mt (caseType b.name c.1 c.2 p))
      b.ctors ms)
    (which : b.ctors[i]? = some (k,.closed (code Γ) :: fs))
    (small : Small (rules s) (.sort b.universeLevel) Γ)
    (body : Typed (rules s) Δ g (branchType b.name k Γ fs p))
    (method : ms[i]? = some (adapt Γ g))
    (args : SubstMor (rules s) Γ Δ σ) {xs : List (Tm Tower.Head m)}
    (tail : List.Forall₂ (fun f x => Typed (rules s) Δ x (liftClosed (Field.type b.name f))) fs xs) :
    let all := telescopeArgs Γ σ ++ xs
    let subject := appSpine (liftClosed (curry Γ (.const k))) all
    let call := recApp b.elim (p :: ms)
    let result := appSpine g (all ++ (recArgs fs xs).map call)
    Equal (rules s) Δ (call subject) result (.app p subject) := by
  intro all subject call result
  have defn := constructor_beta (setting s).levels (level s _) small
    (declared s (ctor_mem s hb (List.mem_of_getElem? which))) (formed s) args tail
  have app := Derivable.appCong (.refl (applied_recursor s hb motive branches)) defn
  rw [inst0_motiveApp] at app
  have move := Derivable.appCong (.refl motive) defn
  have act := (compute s hb wf motive branches which small body method args tail).2
  unfold call recApp
  rw [appSpine_concat]
  refine .trans app ?_
  unfold recApp at act
  rw [appSpine_concat] at act
  exact .convEq act move.symm (.sort _)

end Prefix

/-- Finite trees over the constructor alphabet. Every field of
the blocks considered below is a direct recursive child. -/
def Recursive (b : Block) : Prop :=
  ∀ {k fs}, (k,fs) ∈ b.ctors → ∀ f ∈ fs, f = .recursive

theorem Recursive.fields (h : Recursive b) {R : Rules Tower.Head} : Fields R b := by
  intro k fs F row mem
  have clash := h row _ mem
  contradiction

abbrev Closed := Tm Tower.Head 0

/-- Every closed inhabitant needs a finite base case. A nullary row
works, but so does any nonrecursive row with inhabited payloads. -/
def BaseCase (b : Block) : Prop :=
  ∃ k fs xs, (k,fs) ∈ b.ctors ∧ Field.recursive ∉ fs ∧
    List.Forall₂ (fun f x => Typed (rules s) .nil x (liftClosed (Field.type b.name f))) fs xs

theorem inhabited_iff (h : b ∈ s.blocks) :
    (∃ x, Typed (rules s) .nil x (.const b.name)) ↔ BaseCase s b := by
  constructor
  · rintro ⟨t,typed⟩
    obtain ⟨r,red⟩ := Typed.reducible (S := setting s) (laws s) (constants s) typed .nil
    obtain ⟨pack,eq,fields⟩ := Reducible.inductive_view (T := b.name) (ctors := b.ctors)
      (role s (head_mem s h)) r
    rw [eq] at red
    change IndRedTm (setting s) .nil b.name b.ctors pack t at red
    refine IndRedTm.rec
      (motive_1 := fun _ _ => BaseCase s b)
      (motive_2 := fun v _ => Typed (rules s) .nil v (.const b.name) → BaseCase s b)
      (motive_3 := fun fs xs _ => BaseCase s b ∨
        (Field.recursive ∉ fs ∧ ((∀ {F}, Field.closed F ∈ fs →
          Reducible (setting s) .nil (liftClosed F) (pack F)) →
          List.Forall₂ (fun f x => Typed (rules s) .nil x (liftClosed (Field.type b.name f))) fs xs)))
      ?_ ?_ ?_ ?_ ?_ ?_ red
    · intro _ _ step _ _ ih
      exact ih step.target
    · intro k fs xs mem _ ih _
      exact ih.elim id fun ok => ⟨k,fs,xs,mem,ok.1,ok.2 (fields mem)⟩
    · intro _ neutral _ val
      exact (ClosedIdentity.no_neutral (no_rigid s) neutral rfl val).elim
    · exact .inr ⟨by simp,fun _ => .nil⟩
    · intro _ _ _ _ _ head _
      exact .inl head
    · intro fs xs F a head _ ih
      rcases ih with hit | ⟨no,tail⟩
      · exact .inl hit
      · refine .inr ⟨by simp [no],fun known => .cons ?_ (tail fun m => known (List.mem_cons_of_mem _ m))⟩
        exact (((known (List.mem_cons_self ..)).escape (laws s)).redTm head).1
  · rintro ⟨k,fs,xs,row,_,args⟩
    obtain ⟨_,decl⟩ := data s h
    exact ⟨_,ctorApp_typed (fun {_ _} => decl.ctor_typing row) args⟩

theorem no_base (h : b ∈ s.blocks)
    (recurs : ∀ {k fs}, (k,fs) ∈ b.ctors → Field.recursive ∈ fs)
    {t : Closed} : ¬ Typed (rules s) .nil t (.const b.name) := by
  intro typed
  obtain ⟨_,_,_,row,none,_⟩ := (inhabited_iff s h).mp ⟨t,typed⟩
  exact none (recurs row)

inductive Tree (b : Block) : Closed → Prop where
  | node {k : DeclName} {fs : List (Field Tower.Head)} {xs : List Closed} :
      (k,fs) ∈ b.ctors → xs.length = fs.length → (∀ x ∈ xs, Tree b x) →
      Tree b (appSpine (.const k) xs)

/-- Stronger than exposing one constructor. All recursive children
reduce to finite constructor trees too. -/
theorem normalize (h : b ∈ s.blocks) (self : Recursive b) {t : Closed}
    (typed : Typed (rules s) .nil t (.const b.name)) :
    ∃ z, Reduces (rules s) t z ∧ Tree b z := by
  obtain ⟨r,red⟩ := Typed.reducible (S := setting s) (laws s) (constants s) typed .nil
  obtain ⟨pack,eq,_⟩ := Reducible.inductive_view (T := b.name) (ctors := b.ctors)
    (role s (head_mem s h)) r
  rw [eq] at red
  change IndRedTm (setting s) .nil b.name b.ctors pack t at red
  refine IndRedTm.rec
    (motive_1 := fun v _ => ∃ z, Reduces (rules s) v z ∧ Tree b z)
    (motive_2 := fun v _ => Typed (rules s) .nil v (.const b.name) →
      ∃ z, Reduces (rules s) v z ∧ Tree b z)
    (motive_3 := fun fs xs _ => (∀ f ∈ fs, f = .recursive) →
      ∃ ys : List Closed, ys.length = fs.length ∧ (∀ y ∈ ys, Tree b y) ∧
        ∀ {a z}, Reduces (rules s) a z →
          Reduces (rules s) (appSpine a xs) (appSpine z ys)) ?_ ?_ ?_ ?_ ?_ ?_ red
  · intro _ _ step _ _ ih
    obtain ⟨z,tail,ok⟩ := ih step.target
    exact ⟨z,step.red.reduces.trans tail,ok⟩
  · intro k fs xs mem _ ih _
    obtain ⟨ys,len,children,steps⟩ := ih (self mem)
    exact ⟨_,steps .refl,.node mem len children⟩
  · intro _ neutral _ val
    exact (ClosedIdentity.no_neutral (no_rigid s) neutral rfl val).elim
  · intro _
    exact ⟨[],rfl,by simp,fun {a z} step => step⟩
  · intro fs xs a _ _ head tail all
    obtain ⟨z,step,tree⟩ := head
    obtain ⟨ys,len,trees,steps⟩ := tail (fun f mem => all f (List.mem_cons_of_mem _ mem))
    refine ⟨z::ys,by simp [len],?_,?_⟩
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | m
      · exact tree
      · exact trees y m
    · intro f g change
      have left := Reduces.congr (f := fun t => Tm.app t a) (fun d => .congAppFun d) change
      have right := Reduces.congr (f := Tm.app g) (fun d => .congAppArg d) step
      exact steps (left.trans right)
  · intro _ _ _ _ _ _ _ all
    have clash := all _ (List.mem_cons_self ..)
    contradiction

private theorem children_equal {xs ys : List Closed}
    (related : FieldsEqual (rules s) .nil b.name fs xs ys)
    (self : ∀ f ∈ fs, f = .recursive)
    (ih : ∀ x ∈ xs, ∀ {y}, Tree b y → Equal (rules s) .nil x y (.const b.name) → x = y)
    (other : ∀ y ∈ ys, Tree b y) : xs = ys := by
  induction related with
  | nil => rfl
  | @cons f fs a z as bs left _ tail =>
    obtain rfl := self f (List.mem_cons_self ..)
    have head := ih a (List.mem_cons_self ..) (other z (List.mem_cons_self ..)) left
    have rest := tail (fun f m => self f (List.mem_cons_of_mem _ m))
      (fun x m => ih x (List.mem_cons_of_mem _ m)) (fun y m => other y (List.mem_cons_of_mem _ m))
    exact congrArg₂ List.cons head rest

theorem tree_injective (h : b ∈ s.blocks) (self : Recursive b) {x z : Closed}
    (left : Tree b x) (right : Tree b z) (eq : Equal (rules s) .nil x z (.const b.name)) :
    x = z := by
  induction left generalizing z with
  | @node k fs xs mem _ _ ih =>
    cases right with
    | @node k' gs ys row _ children =>
      obtain ⟨rfl,rfl,related⟩ := Equal.ctor_injective (S := setting s) (laws s) (constants s) .nil
        (T := b.name) (ctors := b.ctors) (role s (head_mem s h)) mem row eq
      rw [children_equal s related (self mem) ih children]

theorem canonical (h : b ∈ s.blocks) (self : Recursive b) {t : Closed}
    (typed : Typed (rules s) .nil t (.const b.name)) :
    ∃! z, Tree b z ∧ Equal (rules s) .nil t z (.const b.name) := by
  obtain ⟨z,steps,tree⟩ := normalize s h self typed
  have eq := (Reduces.preserve (S := setting s) (facts s) (roots s) (heads s) .nil steps typed).2
  exact ⟨z,⟨tree,eq⟩,fun y hy => tree_injective s h self hy.1 tree (.trans hy.2.symm eq)⟩

namespace Examples

def bit : Block :=
  ⟨`Bit,`bitRec,[(`on,[]),(`off,[])],.const 0,.const 0⟩

def tree : Block :=
  ⟨`Tree,`treeRec,[(`leaf,[]),(`fork,[.recursive,.recursive])],.const 0,.const 1⟩

def library (l : Levels) : Library l where
  blocks := [naturals l,bit,tree]
  distinct := by
    change [J,num,numRec,zero,succ,`Bit,`bitRec,`on,`off,`Tree,`treeRec,`leaf,`fork].Nodup
    decide
  ordered := by
    refine .extend (bs := [naturals l,bit]) (b := tree)
      (.extend (bs := [naturals l]) (b := bit)
        (.extend (bs := []) (b := naturals l) .start (natural_fields l)) ?_) ?_
    · intro k fs F row h
      simp only [bit,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at row
      rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at h
    · intro k fs F row h
      simp only [tree,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at row
      rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at h

theorem separate (l : Levels) {p : Tm Tower.Head 0} :
    ¬ Typed (rules (library l)) .nil p (.id (.const `Tree) (.const `leaf)
      (.app (.app (.const `fork) (.const `leaf)) (.const `leaf))) :=
  disjoint (library l) (b := tree) (by simp [library]) (k := `leaf) (fs := [])
    (k' := `fork) (gs := [.recursive,.recursive])
    (by simp [tree]) (by simp [tree]) (by decide)
    (xs := []) (ys := [.const `leaf, .const `leaf])

theorem duplicate (l : Levels) :
    ¬ ((table l [naturals l,bit,bit]).map Prod.fst).Nodup := by
  change ¬ [J,num,numRec,zero,succ,`Bit,`bitRec,`on,`off,`Bit,`bitRec,`on,`off].Nodup
  decide

end Examples

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.NumbersWithFamilies
