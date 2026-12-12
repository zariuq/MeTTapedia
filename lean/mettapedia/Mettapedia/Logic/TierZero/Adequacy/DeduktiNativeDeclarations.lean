module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativePattern

/-! Live Dedukti declarations and staged first-order algebraic rewrite rules.
An opaque theorem needs a closed proof of its asserted type. Only a
definition supplies a body to delta conversion. A staged rule has no
reduction authority until both sides are checked and installed together. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
open Mettapedia.GSLT.LanguageDef LF LFTyping
open Mettapedia.GSLT.Dedukti (HasType Theory algebraic patternVars headConst)

inductive Declaration where | constant | definable | definition | theoremDecl deriving DecidableEq, Repr

def enter (s : Session) (entry : Entry) (fresh : s.world.find entry.name = none)
    (typeLive : entry.type < s.arena.rows.size) (bodyLive : ∀ i, entry.body? = some i → i < s.arena.rows.size) :
    Session :=
  let w := {s.world with declarations := entry :: s.world.declarations}
  have freshName : entry.name ∉ s.world.declarations.map Entry.name := by
    intro present
    obtain ⟨d,mem,eq⟩ := List.mem_map.mp present
    have deny := List.find?_eq_none.mp fresh d mem
    simp [eq] at deny
  s.installWorld w ⟨by
    intro d mem
    cases List.mem_cons.mp mem with
    | inl same => exact same ▸ And.intro typeLive bodyLive
    | inr old => exact s.registryLive.decl d old, s.registryLive.rule⟩
    (by simpa [w,World.Unique] using And.intro freshName s.unique) (s.world.add_decl _ entry fresh)

def definitionBody (s : Session) (id type : Nat) :
    Option { b : Nat // b < s.arena.rows.size ∧ HasType profile (s.world.source s.arena) [] (den s.arena b) (den s.arena type) } := do
  let ⟨.typing ctx tm ty,valid⟩ ← s.parent id | none
  if ok : ctx = [] ∧ ty = type then
    return ⟨tm,valid.live.2.1,by simpa only [Judgment.Holds,ok.1,List.map_nil,ok.2] using valid.holds⟩
  else none

def declaredRole (s : Session) (role : Declaration) (name : String) (type : Nat) (body : Option Nat) :
    Option {r : Role // ∀ i, (⟨name,type,r⟩ : Entry).body? = some i → i < s.arena.rows.size} :=
  match role,body with
  | .constant,none => some ⟨.opaque,by intro i h; contradiction⟩
  | .definable,none => some ⟨.definable,by intro i h; contradiction⟩
  | .definition,some p => do
    let b ← definitionBody s p type
    return ⟨.body b.val,by intro i h; cases Option.some.inj h; exact b.property.1⟩
  | .theoremDecl,some p => do
    let _ ← definitionBody s p type
    return ⟨.opaque,by intro i h; contradiction⟩
  | _,_ => none

/-- All four declarations return the resident constant term. Conversion of
a supplied body to its advertised type may already have been certified by
a preceding CONV step. Existing names refuse before any publication. -/
def Session.declare (s : Session) (role : Declaration) (name : String) (typeProof : Nat) (bodyProof : Option Nat := none) :
    Option (Session × Nat) := do
  if fresh : s.world.find name = none then
    let ⟨.typing ctx type sort,checked⟩ ← s.parent typeProof | none
    guard ctx.isEmpty
    let _ ← sortAt s.arena sort
    let entry ← declaredRole s role name type bodyProof
    let out := enter s ⟨name,type,entry.val⟩ fresh checked.live.2.1 entry.property
    out.syntax (.con name)
  else none

structure Candidate where
  leftProof : Nat
  rightProof : Nat
  deriving Repr, DecidableEq

/-- Conditions certified before giving a rule operational authority. The
global metatheoretic properties of the extended theory remain explicit. -/
structure RuleAdmission (w : World) (g : Arena) (r : Law) : Prop where
  typed : ∃ (ctx : Ctx) (a : Term), ctx.length = r.arity ∧
    HasType profile (w.source g) ctx (den g r.lhs) a ∧ HasType profile (w.source g) ctx (den g r.rhs) a
  declared : ∃ n e, headConst (den g r.lhs) = some n ∧ w.find n = some e ∧ e.role = .definable
  shape : algebraic true (den g r.lhs) = true
  linear : (patternVars (den g r.lhs)).Nodup
  constrained : ∀ i < r.arity, i ∈ patternVars (den g r.lhs)
  wellScoped : WellScoped r.arity (den g r.lhs) ∧ WellScoped r.arity (den g r.rhs)

structure Prepared (s : Session) where
  law : Law
  live : law.lhs < s.arena.rows.size ∧ law.rhs < s.arena.rows.size
  admission : RuleAdmission s.world s.arena law

/-- This checked fragment uses explicit typed pattern judgments under their
metavariable telescope. Nonlinear and higher-order patterns can be submitted
to a richer admission policy separately. -/
def Session.stage (s : Session) (candidate : Candidate) : Option (Prepared s) := do
  let ⟨.typing ctx l a,left⟩ ← s.parent candidate.leftProof | none
  let ⟨.typing ctx' r b,right⟩ ← s.parent candidate.rightProof | none
  let ⟨li,atL⟩ ← observed (inspect s.arena l)
  let ⟨ri,atR⟩ ← observed (inspect s.arena r)
  let ⟨sym,headRead⟩ ← observed li.head
  let ⟨decl,reg⟩ ← observed (s.world.find sym)
  if ok : ctx = ctx' ∧ a = b ∧ decl.role = .definable ∧ li.algebraic = true ∧ li.linear = true ∧
      (∀ i ∈ Finset.range ctx.length, i ∈ li.vars) ∧ li.need ≤ ctx.length ∧ ri.need ≤ ctx.length then
    let law : Law := ⟨ctx.length,l,r⟩
    have L := Option.some.inj (atL.symm.trans (inspect_live _ left.live.2.1))
    have R := Option.some.inj (atR.symm.trans (inspect_live _ right.live.2.1))
    return ⟨law,⟨left.live.2.1,right.live.2.1⟩,by
      obtain ⟨ctxEq,tpEq,defined,pattern,linear,constrained,scopedL,scopedR⟩ := ok
      refine ⟨⟨ctx.map (den s.arena),den s.arena a,by simp [law],left.holds,?_⟩,
        ⟨sym,decl,?_,reg,defined⟩,?_,?_,?_,?_⟩
      · simpa only [Judgment.Holds,←ctxEq,←tpEq] using right.holds
      · simpa only [law,← termInfo_head,←L] using headRead
      · rw [← (termInfo_algebraic _).2,← L]; simp [headRead,pattern]
      · exact of_decide_eq_true (by simpa only [law,← termInfo_linear,← L] using linear)
      · intro i bound
        simpa only [L,termInfo_vars,List.mem_toFinset] using constrained i (Finset.mem_range.mpr bound)
      · exact ⟨(termInfo_scope ..).mp (L ▸ scopedL),(termInfo_scope ..).mp (R ▸ scopedR)⟩⟩
  else none

/-- The receiving session rechecks the proposal's source occurrences in its
present world. The previous generation may have acquired new equations. -/
def Session.install (s : Session) (candidate : Candidate) : Option (Session × Nat) := do
  let p ← s.stage candidate
  let w := {s.world with laws := s.world.laws.push p.law}
  let next := s.installWorld w ⟨s.registryLive.decl,by
    intro r mem
    rcases Array.mem_push.mp mem with old | new
    · exact s.registryLive.rule r old
    · exact new ▸ p.live⟩ s.unique (s.world.add_law s.arena p.law)
  return (next,s.world.laws.size)

theorem installed {s out : Session} {slot : Nat} (yes : s.install c = some (out,slot)) :
    slot = s.world.laws.size ∧ out.arena = s.arena ∧ out.proofs = s.proofs ∧
    ∃ r, out.world.laws[slot]? = some r ∧ RuleAdmission s.world s.arena r ∧
      (s.world.source s.arena).Extends (out.world.source out.arena) := by
  obtain ⟨p,_,ret⟩ := Option.bind_eq_some_iff.mp yes
  cases Option.some.inj ret
  -- the installed world is a `have`-built record, matched only at default transparency
  erw [Session.installWorld_world,Session.installWorld_arena,Session.installWorld_proofs]
  exact ⟨rfl,rfl,rfl,p.law,Array.getElem?_push_size,p.admission,s.world.add_law s.arena p.law⟩

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
