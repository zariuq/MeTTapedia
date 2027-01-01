module

public import Mettapedia.Languages.Lean.Spec.Versions.MarkedTyping
public import Mettapedia.Languages.Lean.Spec.Versions.EvidenceTransport

/-!
# Transporting marked bodies between branches

A constant introduction observes its accessible type and arity.
A conversion may additionally observe the value of the constant.
In particular, losing permission for an otherwise identical type is
enough to invalidate reuse.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Marked

open Evidence
open _root_.Lean (Name DefinitionSafety)

variable {t u : Theory} {s : DefinitionSafety} {U : Nat}
    {Γ : List LocalDecl} {x T : Expr} {n : Name} {ci : ConstInfo}

private theorem stored (s : DefinitionSafety) (found : t.visible.lookup n = some ci) :
    Supports t s (fun u => u.visible.lookup n = some ci) :=
  Supports.single (d := .declaration n ci) found

private theorem typeRead (found : t.visible.lookup n = some ci) (ok : constAllowed s ci) :
    Supports t s (fun u => ∃ c, u.visible.lookup n = some c ∧ constAllowed s c ∧
      c.uvars = ci.uvars ∧ c.type = ci.type) :=
  Supports.single (d := .signature n ci.uvars ci.type) ⟨ci,found,ok,rfl,rfl⟩

theorem Body.support (proof : Body t U s Γ x T) : Supports t s (fun u => Body u U s Γ x T) := by
  induction proof with
  | var h => exact .pure fun _ _ => .var h
  | sort wf => exact .pure fun _ _ => .sort wf
  | const read ok scope ls count =>
    apply (typeRead read ok).map
    rintro u _ ⟨c,seen,allowed,size,ty⟩
    rw [← ty]
    exact .const seen allowed (by rwa [ty,size]) ls (by rwa [size])
  | app _ _ f a => exact (f.both a).map fun _ _ p => .app p.1 p.2
  | lam _ _ a b => exact (a.both b).map fun _ _ p => .lam p.1 p.2
  | pi _ _ a b => exact (a.both b).map fun _ _ p => .pi p.1 p.2
  | cast _ equality a => exact (a.both equality.support).map fun _ _ p => .cast p.1 p.2
  | letE _ _ _ _ a b c => exact (a.both (b.both c)).map fun _ _ p => .letE rfl p.1 p.2.1 p.2.2
  | nat _ found typed => exact ((stored s found).both typed.support).map fun _ _ p => .nat rfl p.1 p.2
  | string rev st typed =>
    obtain ⟨ci,seen,allowed⟩ := st
    apply ((typeRead seen allowed).both typed.support).map
    rintro _ profile ⟨⟨c,found,ok,_⟩,value⟩
    exact .string (profile.revision.symm.trans rev) ⟨c,found,ok⟩ value
  | projection grant hl hlc hΓT eq hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      sort _ hrTys hstepDoms hstepBodies hr0 hsteps hrnext deps hfinal field hallowed obj =>
    have permission := Supports.single (t := t) (s := s) (d := .project _) grant
    have metadata := permission.both ((stored s hl).both (stored s hlc))
    have dependencies := Supports.finite fun i => Supports.when _ fun j =>
      Supports.when _ fun h => Supports.when _ fun uses => (deps i j h uses).support
    have named := Supports.when _ fun h => (eq h).support
    apply (metadata.both (named.both (sort.support.both (obj.both
      (dependencies.both field.support))))).map
    rintro u profile ⟨⟨permitted,family,ctor⟩,equal,universeTy,object,prior,final⟩
    exact .projection permitted family ctor hΓT equal hΔC hi hparams hindices hls1 hls2
      hlsScope hctorScope universeTy object hrTys hstepDoms hstepBodies hr0 hsteps hrnext
      (by rw [show (rules u).guard = (rules t).guard from profile.projection.symm]; exact prior) hfinal final (profile.field.mp hallowed)

theorem Body.grow (more : Grows t u) (proof : Body t U s Γ x T) : Body u U s Γ x T := by
  obtain ⟨_,facts,transport⟩ := proof.support
  exact transport u ⟨more.revision,more.guard⟩ (preserved more facts)

end Mettapedia.Languages.Lean.Spec.Revision.Marked
