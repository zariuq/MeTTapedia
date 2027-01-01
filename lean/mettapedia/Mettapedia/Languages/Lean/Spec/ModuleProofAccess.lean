module

public import Mettapedia.Languages.Lean.Spec.ModuleSurfaceSharing
public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Keep the theorem's identity, ask for a proof only at reduction

Changing the name of a theorem can change every type that mentions
it. A provider can instead store a single theorem. The caller asks
a separate question when a reduction needs the proof. Below, an
arbitrary sequence of such questions may branch on the answers.
The statement, any ordinary definition, absence, and the newer
opacity rule need no access question.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)
open Mettapedia.Machines.ReadOnlyQuery (Program run Agrees run_eq_of_agrees)

/-- The name represents this record in a shared table. A hidden
definition stays hidden. A theorem retains its checked proof. -/
def store (hasDefinition : Bool) : ConstInfo → ConstInfo
  | c@(.defnInfo ..) => if hasDefinition then c else header c
  | c => c

def hasDefinition : ConstInfo → Bool
  | .defnInfo .. => true
  | _ => false

def showProof (yes : Bool) : ConstInfo → ConstInfo
  | c@(.thmInfo ..) => if yes then c else header c
  | c => c

/-- Agreement is needed precisely if a proof might be supplied. -/
def Grants (yes : Bool) (c x : ConstInfo) : Prop :=
  ∀ n k t b, c = .thmInfo n k t b → (yes = true ↔ x = c)

variable {c x y : ConstInfo} {yes : Bool} {r : Revision} {e : Env}
  {n : Name} {U : Nat} {s : DefinitionSafety} {ls ls' : List VLevel}

theorem recovered (a : Presents c x) (grant : Grants yes c x) :
    exposed r (showProof yes (store (hasDefinition x) c)) = exposed r x := by
  cases a with
  | full c =>
    cases c with
    | thmInfo n k t b =>
      rw [(grant n k t b rfl).mpr rfl]
      rfl
    | _ => rfl
  | theoremBody n k t b =>
    cases yes with
    | false => rfl
    | true => cases (grant n k t b rfl).mp rfl
  | _ => rfl

theorem stored_iff (a : Presents c x) (b : Presents c y) :
    store (hasDefinition x) c = store (hasDefinition y) c ↔
      hasDefinition x = hasDefinition y := by
  cases a <;> cases b <;> simp [store, hasDefinition, header, statement]

/-- The permission follows the selected name. Renaming all names
inside the stored type or body can be done first. -/
theorem showProof_rename (x : ConstInfo) (f : Name → Name) :
    showProof yes (x.rename f) = (showProof yes x).rename f := by
  cases x <;> cases yes <;> rfl

abbrev Permission := Name → Bool

def restrict (e : Env) (allow : Permission) : Env :=
  { e with lookup := fun m => (e.lookup m).map (showProof (allow m)) }

theorem typing_any (e : Env) (allow : Permission) :
    Check.constJ (restrict e allow) U s n ls ls' = Check.constJ e U s n ls ls' := by
  simp only [Check.constJ, restrict]
  cases e.lookup n with
  | none => rfl
  | some d => cases d <;> cases allow n <;> rfl

theorem includes (e : Env) (allow : Permission) : (restrict e allow).View e := by
  intro m d h
  simp only [restrict, Option.map_eq_some_iff] at h
  obtain ⟨entry, found, rfl⟩ := h
  refine ⟨entry, found, ?_⟩
  cases entry <;> cases allow m <;> first | exact .all _ | exact shown _

/-- A proof observation uses the same lookup as any other head.
The type of the response includes `none`, even for a visible name. -/
def demand (r : Revision) (e : Env) (U : Nat) (s : DefinitionSafety)
    (n : Name) (ls : List VLevel) : Program Name Bool (Option (Expr × Expr)) :=
  match r, e.lookup n with
  | .v436, some (.thmInfo ..) =>
    .read n fun allowed => .pure (if allowed then r.unfoldAt e U s n ls else none)
  | _, _ => .pure (r.unfoldAt e U s n ls)

theorem demand_eq (allow : Permission) :
    (run allow (demand r e U s n ls)).answer = r.unfoldAt (restrict e allow) U s n ls := by
  cases r <;> cases h : e.lookup n with
  | none => simp [run, demand, Revision.unfoldAt, Revision.visible, Env.hideProofs, restrict, Check.deltaJ, h]
  | some d =>
    cases d <;> cases hn : allow n <;>
      simp only [demand, run, Revision.unfoldAt, Revision.visible, Env.hideProofs,
        restrict, Check.deltaJ, h, hn, Option.map_some] <;> rfl

theorem no_demand_new (allow : Permission) :
    (run allow (demand .v438 e U s n ls)).reads = [] := by
  simp [demand, run]

theorem reads_proof (allow : Permission) {m k t b} (hit : e.lookup n = some (.thmInfo m k t b)) :
    (run allow (demand .v436 e U s n ls)).reads = [(n, allow n)] := by
  simp [demand, run, hit]

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication
