module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmissionFreezing
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeAuthoredAdmissionFreezing
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessStore
import all Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessStore
import all Init.Control.Basic
import all Init.Data.Option.Basic
import all Init.Data.Option.Lemmas
@[expose] public section

/-! # Source-declaration origins of rows allocated by native syntax emission -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeCompleteness HOLNativeInference HOLNativeTermGraph Compiler SignatureFormation

open Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness (intern_rows)

private theorem Origins.putType (b : Origins sig m g) (k : TyKey) (permit : OpArity m k) :
    Origins sig m (putType g k).1 := by
  refine ⟨b.function,?_,fun i c t r => (b.constants i c t r).later (putType_extends g k)⟩
  intro i row rr
  rcases intern_rows id g.types k rr with old | same
  · exact b.operators _ _ old
  · exact same.symm ▸ permit

private theorem Origins.putTerm (b : Origins sig m g) (n : TermNode) (permit : Use sig m.vocabulary g n.key) :
    Origins sig m (putNode g n).1 := by
  refine ⟨b.function,b.operators,?_⟩
  intro i c t key
  obtain ⟨row,r,k⟩ := Option.map_eq_some_iff.mp key
  apply Use.later (e := putNode_extends g n)
  rcases intern_rows TermNode.key g.terms n r with old | same
  · exact b.constants i c t (by simp [keyAt?,old,k])
  · subst row; exact k ▸ permit

private theorem Origins.newType (b : Origins sig m g) (permit : OpArity m k) (run : mkType g k = some (out,i)) :
    Origins sig m out := by
  unfold mkType at run; split at run <;> try contradiction
  cases Option.some.inj run; exact b.putType k permit

private theorem Origins.arrow (b : Origins sig m g) (run : mkArrow g x y = some (out,i)) : Origins sig m out :=
  b.newType (k := .op g.ops.fnOp [x,y]) b.function run

private theorem Origins.constant (b : Origins sig m g) (use : Use sig m.vocabulary g (.const c t))
    (run : mkConst g c t = some (out,i)) : Origins sig m out := by
  obtain ⟨_,_,endp⟩ := Option.bind_eq_some_iff.mp run; cases Option.some.inj endp
  exact b.putTerm _ use

private theorem Origins.free (b : Origins sig m g) (run : mkFree g n t = some (out,i)) : Origins sig m out := by
  obtain ⟨_,_,endp⟩ := Option.bind_eq_some_iff.mp run; cases Option.some.inj endp
  exact b.putTerm _ trivial

private theorem Origins.application (b : Origins sig m g) (run : appCode g f a = some (out,i)) : Origins sig m out := by
  obtain ⟨fn,_,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨arg,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨shape,_,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest <;> try contradiction
  obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp rest; cases Option.some.inj ret
  exact b.putTerm _ trivial

private theorem Origins.lambda (b : Origins sig m g) (run : lambdaCode g d x = some (out,i)) : Origins sig m out := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨mid,t⟩,arrow,ret⟩ := Option.bind_eq_some_iff.mp rest; cases Option.some.inj ret
  exact (b.arrow arrow).putTerm _ trivial

private theorem Origins.abstract (b : Origins sig m g) (run : «abstract» g n d x = some (out,i)) : Origins sig m out := by
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨a,closed,last⟩ := Option.bind_eq_some_iff.mp rest
  have middle : Origins sig m a.graph :=
    ⟨a.extendsGraph.ops ▸ b.function,fun i k r => b.operators i k (HOLNativeAuthoredAdmission.close_types closed ▸ r),
      fun i c t r => (b.constants i c t (HOLNativeAuthoredAdmission.close_constants closed r)).later a.extendsGraph⟩
  exact middle.lambda last

private theorem Origins.renamed (b : Origins sig m g) (out : Graph)
    (ops : out.ops = g.ops) (tys : out.types = g.types) (terms : out.terms = g.terms) : Origins sig m out := by
  have e : Extends g out := ⟨ops.symm,fun r => tys ▸ r,fun r => terms ▸ r⟩
  exact ⟨ops ▸ b.function,fun i k r => b.operators i k (tys ▸ r),fun i c t r =>
    (b.constants i c t (by simpa [keyAt?,terms] using r)).later e⟩

mutual
  theorem emit_type {m : Manifest} (sync : Agreement sig m) (t : Ty) (formed : TypeFormed sig t)
      (g h : Graph) (i : Id) (bank : Origins sig m g) (run : (emitType m.vocabulary t).run g = some (i,h)) :
      Origins sig m h ∧ TypeAt m.vocabulary h i t := by
    cases t with
    | var n =>
      change (mkType g (.var n)).map (fun p => (p.2,p.1)) = some (i,h) at run
      obtain ⟨⟨_,_⟩,mk,eq⟩ := Option.map_eq_some_iff.mp run; cases eq
      exact ⟨bank.newType (k := .var n) trivial mk,.var (mkType_result mk)⟩
    | op sym args =>
      simp only [emitType,StateT.run,bind,StateT.bind,fetch,issue] at run
      obtain ⟨⟨k,before⟩,find,next⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨tag,f,eq⟩ := Option.map_eq_some_iff.mp find; cases eq
      obtain ⟨⟨xs,mid⟩,children,last⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨⟨_,_⟩,make,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
      obtain ⟨opOK,childrenOK⟩ := (show _ ∧ _ by simpa [TypeFormed] using formed)
      obtain ⟨sub,typed⟩ := emit_types sync args childrenOK g mid xs bank children
      have valid : OpArity m (.op k xs) := by change _ = some xs.length; rw [typed.length]; exact arity sync f opOK
      exact ⟨sub.newType valid make,.op f (mkType_result make) (typed.later (intern_mkType make).grows)⟩
  theorem emit_types {m : Manifest} (sync : Agreement sig m) (ts : List Ty) (formed : ∀ t ∈ ts, TypeFormed sig t)
      (g h : Graph) (is : List Id) (bank : Origins sig m g) (run : (emitTypes m.vocabulary ts).run g = some (is,h)) :
      Origins sig m h ∧ TypesAt m.vocabulary h is ts := by
    cases ts with
    | nil => cases Option.some.inj run; exact ⟨bank,.nil⟩
    | cons t ts =>
      obtain ⟨⟨i,mid⟩,head,next⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨ids,last⟩,tail,done⟩ := Option.bind_eq_some_iff.mp next; cases Option.some.inj done
      obtain ⟨a,x⟩ := emit_type sync t (formed _ List.mem_cons_self) _ _ _ bank head
      obtain ⟨b,xs⟩ := emit_types sync ts (fun v mem => formed v (List.mem_cons_of_mem _ mem)) _ _ _ a tail
      exact ⟨b,.cons (x.later (emitTypes_interns _ _ _ _ _ tail).grows) xs⟩
end

theorem emit_term {m : Manifest} (sync : Agreement sig m) (ok : AnnotationsFormed sig t)
    (bank : Origins sig m g) (run : (emitTerm m.vocabulary ctx t).run g = some (i,h)) : Origins sig m h := by
  induction ok generalizing ctx g i h with
  | constant ty instanceOK =>
    obtain ⟨⟨k,old⟩,f,r⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,lookup,eq⟩ := Option.map_eq_some_iff.mp f; cases eq
    obtain ⟨⟨id,mid⟩,ts,last⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨⟨_,_⟩,built,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
    obtain ⟨new,typed⟩ := emit_type sync _ ty _ _ _ bank ts
    exact new.constant ⟨_,_,lookup,typed,instanceOK⟩ built
  | free ty =>
    obtain ⟨⟨id,mid⟩,ts,last⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,built,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
    exact (emit_type sync _ ty _ _ _ bank ts).1.free built
  | bound n =>
    obtain ⟨⟨id,mid⟩,f,last⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp f; cases eq
    cases Option.some.inj last
    exact bank.putTerm _ trivial
  | app _ _ f x =>
    obtain ⟨⟨a,mid⟩,l,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨b,last⟩,r,put⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,_⟩,built,eq⟩ := Option.map_eq_some_iff.mp put; cases eq
    exact (x (f bank l) r).application built
  | abs ty _ body =>
    obtain ⟨⟨id,mid⟩,ts,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨x,term⟩,r,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,_⟩,built,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
    exact (body (emit_type sync _ ty _ _ _ bank ts).1 r).lambda built

/-- Named BETA also reads the type annotation at each written variable,
including variables underneath a binder. -/
inductive NamedAnnotations (sig : Signature) : SourceTerm → Prop where
  | var : TypeFormed sig t → NamedAnnotations sig (.var n t)
  | const : TypeFormed sig t → ConstantInstance sig c t → NamedAnnotations sig (.const c t)
  | app : NamedAnnotations sig f → NamedAnnotations sig x → NamedAnnotations sig (.app f x)
  | abs : TypeFormed sig t → NamedAnnotations sig b → NamedAnnotations sig (.abs n t b)

private theorem push_name (_bank : Origins sig m g) (ran : pushNamed g key = some (out,i))
    (one : ∀ mid x, compileNamed g key = some (mid,x) → Origins sig m mid) : Origins sig m out := by
  obtain ⟨⟨mid,x⟩,built,done⟩ := Option.bind_eq_some_iff.mp ran
  have eq := Option.some.inj done
  exact (one mid x built).renamed out (congrArg (fun z : Graph × Id => z.1.ops) eq).symm
    (congrArg (fun z : Graph × Id => z.1.types) eq).symm (congrArg (fun z : Graph × Id => z.1.terms) eq).symm

theorem emit_named {m : Manifest} (sync : Agreement sig m) (ok : NamedAnnotations sig t)
    (bank : Origins sig m g) (run : (emitNamed m.vocabulary t).run g = some (i,h)) : Origins sig m h := by
  induction ok generalizing g i h with
  | var ty =>
    obtain ⟨⟨id,mid⟩,ts,last⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨_,_⟩,put,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
    let a := (emit_type sync _ ty _ _ _ bank ts).1
    exact push_name a put (fun mid i one => a.free one)
  | const ty permission =>
    obtain ⟨⟨k,old⟩,f,r⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,lookup,eq⟩ := Option.map_eq_some_iff.mp f; cases eq
    obtain ⟨⟨id,mid⟩,ts,last⟩ := Option.bind_eq_some_iff.mp r
    obtain ⟨⟨_,_⟩,put,eq⟩ := Option.map_eq_some_iff.mp last; cases eq
    obtain ⟨a,typed⟩ := emit_type sync _ ty _ _ _ bank ts
    exact push_name a put (fun mid i one => a.constant ⟨_,_,lookup,typed,permission⟩ one)
  | app _ _ f x =>
    obtain ⟨⟨a,mid⟩,l,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨b,last⟩,r,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,_⟩,put,eq⟩ := Option.map_eq_some_iff.mp done; cases eq
    have old := x (f bank l) r
    apply push_name old put
    intro g i one
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp one
    obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_,_,app⟩ := Option.bind_eq_some_iff.mp built
    exact old.application app
  | abs ty _ b =>
    obtain ⟨⟨id,mid⟩,ts,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨j,last⟩,r,done⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨_,_⟩,put,eq⟩ := Option.map_eq_some_iff.mp done; cases eq
    have old := b (emit_type sync _ ty _ _ _ bank ts).1 r
    apply push_name old put
    intro g i one
    obtain ⟨_,_,ap⟩ := Option.bind_eq_some_iff.mp one
    exact old.abstract ap

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeManifestSignature

end
