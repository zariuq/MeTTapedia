module

public import Mettapedia.Languages.Lean.Spec.Versions.ConversionReuse

/-!
# A reusable entry checked over a sparse environment

A caller proposes the names, kind of access and equations needed to
prove a conversion. A successful check in the reduced environment
suffices for any revised history supplying these observations. Missing
names can cause an incomplete proposal to fail, never a successful
entry without justification. An entry with a checked field cannot be
constructed by merely deserializing a purported positive answer.

Public signatures may hide bodies. This implementation uses only
safe declarations for such reads. The uniform safety condition
required by the existing environment view theorem follows from the
safe use. A full record read remains available for unfolding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Store

open Evidence Check
open _root_.Lean (Name)

inductive Access
  | signature (name : Name)
  | declaration (name : Name)

inductive Row
  | signature (name : Name) (levels : Nat) (type : Expr)
  | declaration (name : Name) (value : ConstInfo)

def Row.name : Row → Name
  | .signature n .. | .declaration n .. => n

def Row.observation : Row → Need
  | .signature n U A => .signature n U A
  | .declaration n ci => .declaration n ci

def Row.showing : Row → ConstInfo
  | .signature n U A => .axiomInfo n U A false
  | .declaration _ ci => ci

def read (t : Theory) : Access → Option Row
  | .signature n => do
    let ci ← t.visible.lookup n
    if constAllowed .safe ci then some (.signature n ci.uvars ci.type) else none
  | .declaration n => (t.visible.lookup n).map (.declaration n)

structure Request where
  levels : Nat
  context : List LocalDecl
  left : Expr
  right : Expr
  type : Expr

def Fact (t : Theory) (q : Request) :=
  Derives t q.levels .safe q.context q.left q.right q.type

structure Inputs where
  rows : List Row
  laws : List Equation

def capture (t : Theory) (keys : List Access) (laws : List Equation) : Option Inputs :=
  (keys.mapM (read t)).map (fun entries => ⟨entries,laws⟩)

def Inputs.env (d : Inputs) : Env :=
  ⟨fun n => (d.rows.find? fun row => nameEqB row.name n).map Row.showing,false⟩

def Inputs.needs (d : Inputs) : List Need :=
  d.rows.map Row.observation ++ d.laws.map Need.equation

def Inputs.search (d : Inputs) (q : Request) (fuel : Nat) : Res Unit :=
  checkResC false .semEqZero d.env d.laws [] q.levels .safe fuel q.context q.left q.right q.type

variable {t u : Theory} {q : Request} {d : Inputs} {fuel : Nat} {eqL : List Equation}

theorem search_eq (d : Inputs) (q : Request) (fuel : Nat) :
    d.search q fuel =
      checkRes false .semEqZero d.env d.laws [] q.levels .safe fuel q.context q.left q.right q.type :=
  checkResC_eq ..

private theorem visible_signature {ci : ConstInfo} (yes : constAllowed .safe ci)
    (n : Name) : ConstInfo.ShownOf (.axiomInfo n ci.uvars ci.type false) ci := by
  refine .statement _ _ ?_
  intro s _
  constructor
  · intro h
    cases yes.1 h
  · intro h
    exact (yes.2 h rfl).elim

theorem sparse_view (observed : Matches t .safe d.needs) : d.env.View t.visible := by
  intro n shown hit
  obtain ⟨row,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have required := observed row.observation
    (List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some found)))
  have name := List.find?_some found
  rw [← nameEqB_iff.mp name]
  cases row with
  | declaration _ ci => exact ⟨ci,required,.all _⟩
  | signature key U A =>
    obtain ⟨ci,value,allowed,rfl,rfl⟩ := required
    exact ⟨ci,value,visible_signature allowed key⟩

theorem sparse_laws (observed : Matches t .safe d.needs) :
    ∀ df ∈ d.laws, t.equations df :=
  fun df mem => observed (.equation df) (List.mem_append_right _ (List.mem_map_of_mem mem))

theorem accepted (yes : d.search q fuel = .ok ()) (revised : t.revision = .v438)
    (observed : Matches t .safe d.needs) : Fact t q := by
  rw [search_eq] at yes
  have typed := check_sound (eqs := fun df => df ∈ d.laws) (eqL := d.laws) (arithL := [])
    (fuel := fuel) (ext := false) (pg := .semEqZero) (E := d.env)
    (U := q.levels) (safety := .safe) (Γ := q.context)
    (fun _ m => m) (fun _ m => nomatch m) (congrArg Res.isOk yes)
  apply Core.lift
  rw [Theory.guard,revised]
  exact typed.ofView (sparse_view observed) (sparse_laws observed)

structure Entry (q : Request) where
  inputs : Inputs
  fuel : Nat
  checked : inputs.search q fuel = .ok ()

def save (q : Request) (d : Inputs) (fuel : Nat) : Res (Entry q) :=
  match result : d.search q fuel with
  | .ok () => .ok ⟨d,fuel,result⟩
  | .no => .no
  | .out => .out

def Entry.usable (e : Entry q) (t : Theory) (eqL : List Equation) : Bool :=
  t.revision == .v438 && validate t eqL .safe e.inputs.needs

theorem Entry.sound {e : Entry q} (laws : Core.Complete t eqL)
    (valid : e.usable t eqL) : Fact t q := by
  rw [Entry.usable,Bool.and_eq_true,beq_iff_eq,validate_iff laws] at valid
  exact accepted e.checked valid.1 valid.2

theorem Entry.survives {e : Entry q} {es : List Equation}
    (a : Core.Complete t eqL) (b : Core.Complete u es) (more : Grows t u)
    (valid : e.usable t eqL) : e.usable u es := by
  rw [Entry.usable,Bool.and_eq_true,beq_iff_eq,validate_iff a] at valid
  rw [Entry.usable,Bool.and_eq_true,beq_iff_eq,validate_iff b]
  exact ⟨more.revision.symm.trans valid.1,preserved more valid.2⟩

private theorem read_valid {key : Access} {row : Row}
    (hit : read t key = some row) : Holds t .safe row.observation := by
  cases key with
  | signature n =>
    simp only [read,Option.bind_eq_bind,Option.bind_eq_some_iff] at hit
    obtain ⟨ci,found,permitted⟩ := hit
    split at permitted
    · rename_i ok
      cases permitted
      exact ⟨ci,found,ok,rfl,rfl⟩
    · contradiction
  | declaration n =>
    obtain ⟨ci,found,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact found

private theorem captured {keys : List Access} {rows : List Row}
    (ok : keys.mapM (read t) = some rows) : ∀ row ∈ rows, Holds t .safe row.observation := by
  induction keys generalizing rows with
  | nil =>
    simp at ok
    simp [ok]
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
    obtain ⟨row,first,more,rest,reconstructed⟩ := ok
    change some (row :: more) = some rows at reconstructed
    cases reconstructed
    intro item m
    rcases List.mem_cons.mp m with rfl | inRest
    · exact read_valid first
    · exact ih rest _ inRest

theorem capture_valid {keys : List Access} {laws : List Equation}
    (available : ∀ df ∈ laws, t.equations df) (ok : capture t keys laws = some d) :
    Matches t .safe d.needs := by
  obtain ⟨rows,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
  intro fact mem
  rcases List.mem_append.mp mem with row | law
  · obtain ⟨r,m,rfl⟩ := List.mem_map.mp row
    exact captured hit r m
  · obtain ⟨df,m,rfl⟩ := List.mem_map.mp law
    exact available df m

theorem saved_iff :
    (∃ e, save q d fuel = .ok e) ↔ d.search q fuel = .ok () := by
  unfold save
  split <;> rename_i result <;> simp [result]

theorem save_reusable {keys : List Access} {laws : List Equation} {e : Entry q}
    (revised : t.revision = .v438) (table : Core.Complete t eqL)
    (available : ∀ df ∈ laws, t.equations df)
    (found : capture t keys laws = some d) (saved : save q d fuel = .ok e) :
    e.usable t eqL := by
  unfold save at saved
  split at saved
  · cases saved
    rw [Entry.usable,Bool.and_eq_true,beq_iff_eq,validate_iff table]
    exact ⟨revised,capture_valid available found⟩
  · contradiction
  · contradiction

end Mettapedia.Languages.Lean.Spec.Revision.Store
