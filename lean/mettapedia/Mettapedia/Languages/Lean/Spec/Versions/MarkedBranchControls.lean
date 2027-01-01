module

public import Mettapedia.Languages.Lean.Spec.Versions.MarkedBranches

/-!
# One spelling on sibling branches

Three separate histories install the same type and value under the
same name, differing only in the mark. The client can be a definition
submitted alone, a singleton simultaneous declaration, an unsafe axiom
or an unsafe opaque declaration. The permission table characterizes
typed admission for every combination. Negative implications follow
from the occurrence in the term, independently of search fuel.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Marked.Branches

open Source Check
open _root_.Lean (Name Declaration DefinitionSafety DefinitionVal)

def policy : AxiomPolicy := {allowUnsafe := true,allowPartial := true}
def host : Name := `Provider
def client : Name := `Client
def domain : Expr := .sort (.succ .zero)
def use := Expr.const host []

def info (m : DefinitionSafety) : ConstInfo := .defnInfo host 0 domain (.sort .zero) m

def world (m : DefinitionSafety) := Core.insert Theory.empty [info m]

def provider (m : DefinitionSafety) : DefinitionVal :=
  { name := host, levelParams := [], hints := .opaque, safety := m
    type := .sort (.succ .zero), value := .sort .zero, all := [host] }

def reader (m : DefinitionSafety) : DefinitionVal :=
  { provider m with name := client, value := .const host [], all := [client] }

inductive Form
  | individual (mode : DefinitionSafety)
  | simultaneous (mode : DefinitionSafety)
  | assumption
  | opaqueValue

def ask : Form → Declaration
  | .individual s => .defnDecl (reader s)
  | .simultaneous s => .mutualDefnDecl [reader s]
  | .assumption => .axiomDecl {name := client, levelParams := [], type := .const host [], isUnsafe := true}
  | .opaqueValue => .opaqueDecl {
      name := client,levelParams := [],type := .sort (.succ .zero)
      value := .const host [], isUnsafe := true }

def entry : Form → Decl
  | .individual s => .defnDecl client 0 domain use s
  | .simultaneous s => .mutualDecl 0 s [(client,domain,use)]
  | .assumption => .axiomDecl client 0 use true
  | .opaqueValue => .opaqueDecl client 0 domain use true

def allowed (provider : DefinitionSafety) : Form → Bool
  | .individual .unsafe | .simultaneous .unsafe | .assumption => true
  | .individual .partial | .individual .safe | .opaqueValue => decide (provider = .safe)
  | .simultaneous .partial => decide (provider ≠ .unsafe)
  | .simultaneous .safe => false

def result (m : DefinitionSafety) (k : Form) :=
  submit false (world m).guard policy (world m).visible [] [] 16 (ask k)

theorem published (m : DefinitionSafety) : History policy (world m) := by
  have issued : submit false Theory.empty.guard policy Theory.empty.visible [] [] 16
      (.defnDecl (provider m)) = .admitted (.defnDecl host 0 domain (.sort .zero) m) := by
    cases m <;> rfl
  rw [world,Core.insert_eq]
  exact (revision_history (eqL := []) History.empty (fun _ x => nomatch x)
    (by cases m <;> rfl) issued).1

theorem submitted (m : DefinitionSafety) (k : Form) :
    result m k = match k with
      | .simultaneous .safe => .malformed
      | _ => if allowed m k then .admitted (entry k) else .unresolved (entry k) := by
  cases m <;> cases k with
  | individual s | simultaneous s => cases s <;> rfl
  | assumption | opaqueValue => rfl

theorem issued {m : DefinitionSafety} {k : Form} (ok : allowed m k = true) :
    Admissible policy (world m) [entry k] := by
  apply single_iff.mpr
  apply revision_issued (eqL := []) (fuel := 16) (raw := ask k) (fun _ x => nomatch x)
  · cases k with
    | individual s => cases s <;> rfl
    | _ => rfl
  · change result m k = _
    rw [submitted]
    cases k with
    | simultaneous s => cases s <;> simp_all [allowed]
    | _ => exact ite_eq_left ok

private theorem only {m : DefinitionSafety} {n : Name} {c : ConstInfo}
    (read : (world m).visible.lookup n = some c) : c = info m := by
  change (if nameEqB n host then some (info m) else none).map ConstInfo.hideProof = some c at read
  split at read
  · cases read
    rfl
  · cases read

private theorem sources (m : DefinitionSafety) :
    NameSources (NameAvailable (world m).visible .safe) (world m).visible
      (world m).equations .safe where
  constant read permit := by
    obtain rfl := only read
    exact ⟨⟨_,read,permit⟩,trivial⟩
  value read _ body := by
    obtain rfl := only read
    cases body
    trivial
  equation := by rintro _ ⟨_,none,_⟩; cases none

private theorem ordinary_read {m : DefinitionSafety} {T : Expr}
    (h : Derives (world m) 0 .safe [] use use T) : m = .safe := by
  have yes := ((published m).typed h).namesIn (sources m) trivial
  obtain ⟨_,read,permit⟩ := yes.1
  obtain rfl := only read
  cases m <;> simp_all [constAllowed,info,ConstInfo.isPartial,ConstInfo.isUnsafe]

private theorem distinct : host ≠ client := by
  intro eq
  have := nameEqB_iff.mpr eq
  contradiction

theorem permission {m : DefinitionSafety} {k : Form}
    (ok : Admissible policy (world m) [entry k]) : allowed m k = true := by
  cases k with
  | assumption => rfl
  | opaqueValue =>
    have h := (ordinary_iff (d := .opaqueDecl client 0 domain use true)
      (ci := .opaqueInfo client 0 domain use true) rfl rfl).mp ok
    cases h.2.2 with
    | opaqueValue _ _ _ _ body => exact decide_eq_true (ordinary_read body)
  | individual s =>
    by_cases mark : s = .unsafe
    · subst s; rfl
    have h := (individual mark).mp ok
    cases h.2.2 with
    | definition _ _ _ _ _ body =>
      have good := ordinary_read body
      cases s <;> simp [allowed,good]
  | simultaneous s =>
    obtain ⟨level,proof⟩ := simultaneous.mp ok
    cases s with
    | safe => exact (proof.safety rfl).elim
    | «unsafe» => rfl
    | «partial» =>
      apply decide_eq_true
      intro bad
      subst m
      exact inaccessible (n := client) distinct (v := use) List.mem_cons_self (by decide)
        (show Admissible policy (world .unsafe) [.mutualDecl 0 .partial [(client,domain,use)]]
          from ok)

theorem exact_table (m : DefinitionSafety) (k : Form) :
    Admissible policy (world m) [entry k] ↔ allowed m k = true :=
  ⟨permission,issued⟩

theorem singleton_partial :
    (entry (.individual .partial)).infos = (entry (.simultaneous .partial)).infos ∧
    ¬ Admissible policy (world .partial) [entry (.individual .partial)] ∧
    Admissible policy (world .partial) [entry (.simultaneous .partial)] :=
  ⟨rfl,(fun yes => by cases permission yes),issued rfl⟩

theorem unsafe_declarations :
    Admissible policy (world .unsafe) [entry .assumption] ∧
    ¬ Admissible policy (world .unsafe) [entry .opaqueValue] :=
  ⟨issued rfl,fun yes => by cases permission yes⟩

theorem dropped :
    ¬ Admissible policy Theory.empty [entry (.simultaneous .unsafe)] :=
  inaccessible (v := use) distinct List.mem_cons_self (by decide)

end Mettapedia.Languages.Lean.Spec.Revision.Marked.Branches
