module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessNameStore

/-! # Constructive emission of named, higher-order HOL source operands -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

inductive NamesFormed (v : Vocabulary) (ops : Builtins) : SourceTerm → Ty → Prop
  | var (type : SourceType v ops t) : NamesFormed v ops (.var n t) t
  | const (find : v.constants.findIdx? (Const.same · c) = some k) (type : SourceType v ops t) :
      NamesFormed v ops (.const c t) t
  | abs (type : SourceType v ops t) (inside : NamesFormed v ops b c) :
      NamesFormed v ops (.abs n t b) (Ty.function t c)
  | app (function : NamesFormed v ops f (Ty.function d c)) (argument : NamesFormed v ops a d) :
      NamesFormed v ops (.app f a) c

theorem NamesFormed.typed (type : NamesFormed v ops s t) : s.inferType = some t := by
  induction type with
  | var | const => simp [SourceTerm.inferType]
  | abs _ _ r => simp [SourceTerm.inferType,r]
  | app _ _ f x => simp [SourceTerm.inferType,f,x]

private theorem NameCell.typeOf (cell : NameCell v g i k t) (formed : NamesFormed v ops t ty) :
    cell.term.ty = ty := by
  have check := cell.term.checked
  have decoded : (t.toDB []).inferType [] = t.inferType := DBTerm.inferType_toDB [] t
  rw [cell.source,decoded,formed.typed] at check
  exact Option.some.inj check.symm

private theorem typeKey {g : Graph} {i : Id} {row : TermNode} (r : g.terms[i]? = some row) :
    keyAt? g i = some row.key := by simp [keyAt?,r]

theorem author_named (a : Author v g) (f : NamesFormed v g.ops t ty) :
    ∃ i out, (emitNamed v t).run g = some (i,out) ∧ Author v out ∧ Growth g out ∧ NamedLayout v out i t := by
  generalize hop : g.ops = ops at f
  induction f generalizing g with
  | @var t n ft =>
    obtain ⟨d,m,rd,author,e,tt⟩ := author_type a (hop.symm ▸ ft)
    let w := writeNode author.healthy ⟨.free n d,d,0⟩ (.free n d tt.live)
    have run : mkFree m n d = some (w.graph,w.id) := by simp [mkFree,tt.live,guard,w,writeNode]
    let r : Resident v w.graph w.id (CanonicalTerm.free ⟨n,t⟩) :=
      ⟨d,⟨_,w.read⟩,tt.later w.grows,.free (typeKey w.read) (tt.later w.grows)⟩
    obtain ⟨i,out,put,h,e',_,layout⟩ := author_pushName author (NameInputs.var (n := n) tt)
      (by simpa [compileNamed] using run) (intern_mkFree run) w.healthy r (by simp [CanonicalTerm.free,SourceTerm.toDB,boundIndex])
    simp only [StateT.run] at rd
    exact ⟨i,out,by simp [emitNamed,StateT.run,bind,StateT.bind,issue,rd,put],h,e.trans e',layout⟩
  | @const c k t find ft =>
    obtain ⟨d,m,rd,author,e,tt⟩ := author_type a (hop.symm ▸ ft)
    let w := closedConst author.healthy k d tt.live
    have run := closedConst_run author.healthy k d tt.live
    let r : Resident v w.graph w.id (CanonicalTerm.constant c t) :=
      ⟨d,⟨_,w.read⟩,tt.later w.grows,.const find (typeKey w.read) (tt.later w.grows)⟩
    obtain ⟨i,out,put,h,e',_,layout⟩ := author_pushName author (NameInputs.const find tt)
      (by simpa [compileNamed] using run) (intern_mkConst run) w.healthy r (by simp [CanonicalTerm.constant,SourceTerm.toDB])
    simp only [StateT.run] at rd
    exact ⟨i,out,by simp [emitNamed,StateT.run,bind,StateT.bind,issue,fetch,find,rd,put],h,e.trans e',layout⟩
  | @app f d c x ff xx ifn iarg =>
    obtain ⟨l,m,rl,am,em,fl⟩ := ifn a hop
    obtain ⟨r,h,rr,ah,eh,xr⟩ := iarg am (em.graph.ops.symm.trans hop)
    have lf := fl.grow eh
    obtain ⟨_,⟨cf⟩⟩ := lf.cell
    obtain ⟨_,⟨cx⟩⟩ := xr.cell
    have fn : cf.term.ty.destFunction? = some (cx.term.ty,c) := by simp [cf.typeOf ff,cx.typeOf xx]
    let app := CanonicalTerm.applicationOfFunction cf.term cx.term c fn
    obtain ⟨after,j,run,good,ea,⟨res⟩⟩ := app_complete ah.healthy ah.roles cf.resident cx.resident
      (CanonicalTerm.applicationOfFunction_semantics cf.term cx.term c fn)
    have action : compileNamed h (.app l r) = some (after,j) := by simp [compileNamed,cf.row,cx.row,run]
    have canonical : app.term = (SourceTerm.app f x).toDB [] := by simp [app,CanonicalTerm.applicationOfFunction,SourceTerm.toDB,cf.source,cx.source]
    obtain ⟨i,out,put,au,ep,_,layout⟩ := author_pushName ah (.app lf xr) action (intern_mkApp run) good res canonical
    simp only [StateT.run] at rl rr
    exact ⟨i,out,by simp [emitNamed,StateT.run,bind,StateT.bind,issue,rl,rr,put],au,(em.trans eh).trans ep,layout⟩
  | @abs t b c n ft body ib =>
    obtain ⟨d,m,rd,am,em,tt⟩ := author_type a (hop.symm ▸ ft)
    obtain ⟨j,h,rj,ah,eh,child⟩ := ib am (em.graph.ops.symm.trans hop)
    obtain ⟨_,⟨cb⟩⟩ := child.cell
    let var : SourceVar := ⟨n,t⟩
    let abs := CanonicalTerm.abstractFree var cb.term
    obtain ⟨mid,k,run,good,_,⟨r⟩⟩ := abstract_source (b := var) ah.healthy ah.roles cb.resident (tt.later eh.graph)
    have action : compileNamed h (.abs n d j) = some (mid,k) := by simp [compileNamed,cb.row,run,var] at *
    have closed : abs.term = (SourceTerm.abs n t b).toDB [] := by
      simp [abs,CanonicalTerm.abstractFree,cb.source,SourceTerm.toDB,var]
      exact close_named b [] var
    obtain ⟨i,out,put,au,ep,_,layout⟩ := author_pushName ah (.abs (tt.later eh.graph) child) action
      (HOLNativePreservation.intern_abstract run) good r closed
    simp only [StateT.run] at rd rj
    exact ⟨i,out,by simp [emitNamed,StateT.run,bind,StateT.bind,issue,rd,rj,put],au,(em.trans eh).trans ep,layout⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
