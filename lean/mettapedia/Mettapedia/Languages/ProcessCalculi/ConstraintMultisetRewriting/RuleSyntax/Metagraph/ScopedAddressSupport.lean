module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedExportRules
public import Mettapedia.OSLF.Syntax.ContextualSupportSubstitution

/-! # Support of typed part replacement
A successful read introduces no metavariable; a path copy can introduce
only names present in its replacement. All occurrences are accounted for,
including the operator if it is itself a contextual unknown. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Bounds
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open ContextualFamily
open ScopedEncoding (Scope argumentsAt)
open ScopedAddress (At setArg)
variable {S : Signature} {V : Type} {d : V → MetaArity S}
variable (P : V → Prop)
local notation "E" => Ext S d

theorem fields {ar : List (MetaArity S)} {Γ : Ctx S} (xs : Args E ar Γ) :
    BoundedArgs P xs ↔ ∀ i, Bounded P (argumentsAt xs i) := by
  induction ar with
  | nil => cases xs using @Args.casesOn E; exact ⟨fun _ i => i.elim0,fun _ _ h => by cases h⟩
  | cons a rest ih =>
    cases xs using @Args.casesOn E with
    | cons h t =>
      have parts : BoundedArgs P (.cons h t) ↔ Bounded P h ∧ BoundedArgs P t := by
        simp only [BoundedArgs,Bounded,supportArgs,List.forall_mem_append]
      rw [parts,ih t]
      exact ⟨fun ⟨first,later⟩ i => Fin.cases first later i,fun all => ⟨all 0,fun j => all j.succ⟩⟩

private def allowed {s : S.Srt} : (E).Op s → Prop
  | .inl _ => True
  | .inr (.mk x) => P x

private theorem node {Γ : Ctx S} {s : S.Srt} (op : (E).Op s) (xs : Args E ((E).arity op) Γ) :
    Bounded P (.op op xs) ↔ allowed P op ∧ BoundedArgs P xs := by
  cases op with
  | inl o => simp [Bounded,BoundedArgs,support,allowed]
  | inr o => cases o with | mk x => simp [Bounded,BoundedArgs,support,allowed]

private theorem updated {ar : List (MetaArity S)} {Γ : Ctx S} (xs : Args E ar Γ) (i : Fin ar.length)
    (v : Term E ((ar.get i).1 ++ Γ) (ar.get i).2) (old : BoundedArgs P xs) (new : Bounded P v) :
    BoundedArgs P (setArg xs i v) := by
  apply (fields P _).mpr; intro j; rw [ScopedAddress.get_set]
  by_cases eq : j=i
  · subst j; simpa using new
  · rw [Function.update_of_ne eq]; exact (fields P xs).mp old j

variable [DecidableEq S.Srt]
local instance supportSortEq : DecidableEq (Ext S d).Srt := inferInstanceAs (DecidableEq S.Srt)

theorem read_part {Γ : Ctx S} {s : S.Srt} (t : Term E Γ s) (path : Path) (h : Scope E) (v : At h)
    (old : Bounded P t) (read : ScopedAddress.read t path h=some v) : Bounded P v := by
  induction path generalizing Γ s with
  | nil =>
    by_cases same : (Γ,s)=h
    · subst h
      have eq : t=v := by simpa [ScopedAddress.read,PartTransfer.atAs?,PartTransfer.locate] using read
      exact eq ▸ old
    · simp [ScopedAddress.read,PartTransfer.atAs?,PartTransfer.locate,same] at read
  | cons i path ih =>
    cases t using @Term.casesOn E with
    | var => cases read
    | op op xs =>
      by_cases good : i<((E).arity op).length
      · rw [ScopedAddress.read_child op xs ⟨i,good⟩] at read
        exact ih _ ((fields P xs).mp ((node P op xs).mp old).2 ⟨i,good⟩) read
      · simp [ScopedAddress.read,ScopedAddress.outside op xs path h good] at read

theorem replaced {Γ : Ctx S} {s : S.Srt} (t out : Term E Γ s) (path : Path) (h : Scope E) (v : At h)
    (old : Bounded P t) (new : Bounded P v) (write : ScopedAddress.put t path h v=some out) : Bounded P out := by
  induction path generalizing Γ s with
  | nil =>
    by_cases same : (Γ,s)=h
    · subst h
      simp [ScopedAddress.put,PartTransfer.atAs?,PartTransfer.locate] at write
      change v = out at write
      have eq : v=out := write
      exact eq ▸ new
    · simp [ScopedAddress.put,PartTransfer.atAs?,PartTransfer.locate,same] at write
  | cons i path ih =>
    cases t using @Term.casesOn E with
    | var => cases write
    | op op xs =>
      obtain ⟨good,w,child,rfl⟩ := (ScopedAddress.put_cons_iff ..).mp write
      obtain ⟨opOk,children⟩ := (node P op xs).mp old
      exact (node P op _).mpr ⟨opOk,updated P xs ⟨i,good⟩ w children
        (ih _ _ ((fields P xs).mp children ⟨i,good⟩) child)⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedOpening.Export.Bounds
