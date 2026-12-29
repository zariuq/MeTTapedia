module

public import Mettapedia.Languages.Lean.Spec.FamilyBasis
public import Mettapedia.Languages.Lean.Spec.FieldUniverses

/-!
# Reconstructed field universes and the generated records

For a fixed policy, inferred field levels change neither the type
formers, constructors and recursor records nor their computation
equations. The decision to grant the policy still uses the levels.
In particular historical inference can choose a different policy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FamilyRecords

open Expr InductDecl Revision
open FieldUniverses (Assignment group annotate)
open Recursors (Policy)

variable (pick : Assignment) (d : InductDecl) (p : Policy)

theorem data (risk : Bool) : Layout.data (group pick d) risk = Layout.data d risk := by
  rw [Layout.data,FieldUniverses.headers,FieldUniverses.constructors,FieldUniverses.originals,Layout.data]
  simp only [List.filter_map,List.map_map,Function.comp_def,FieldUniverses.record]

theorem count : (group pick d).nminors = d.nminors := by
  rw [nminors,FieldUniverses.constructors,List.length_map,nminors]

theorem rec_name : (group pick d).recNameOf = d.recNameOf := by
  funext i
  rw [recNameOf,FieldUniverses.originals,FieldUniverses.name,recNameOf]

theorem ctor (i : Nat) (c : Constructor) :
    (group pick d).ctorApp i (annotate pick c) = d.ctorApp i c := by
  funext k args
  rw [ctorApp,FieldUniverses.container,ctorApp]
  rfl

theorem operation : p.head (group pick d) = p.head d := by
  funext i k
  rw [Policy.head,rec_name,count,FieldUniverses.arity,Policy.head]
  rfl

theorem recursive (call : Bool) (nf : Nat) :
    p.recursiveField (group pick d) call nf = p.recursiveField d call nf := by
  funext ⟨i,xs,j,is⟩
  simp only [Policy.recursiveField,count,FieldUniverses.arity,operation]
  rfl

theorem motive : p.motive (group pick d) = p.motive d := by
  funext i
  rw [Policy.motive,FieldUniverses.indices,FieldUniverses.application,Policy.motive]
  rfl

theorem fields (c : Constructor) :
    (annotate pick c).fields.map (fun f => p.liftLevels (group pick d) f.type) =
      c.fields.map (fun f => p.liftLevels d f.type) :=
  FieldUniverses.observed (fun f => p.liftLevels d f.type) (fun _ _ => rfl) c.fields (pick c)

theorem minor (i : Nat) (c : Constructor) :
    p.minor (group pick d) i (annotate pick c) = p.minor d i c := by
  simp only [Policy.minor,FieldUniverses.arity,fields,recursive,ctor]
  simp only [annotate,FieldUniverses.length,FieldUniverses.calls]
  rfl

theorem prefixTel : p.prefixTel (group pick d) = p.prefixTel d := by
  simp only [Policy.prefixTel,Policy.motives,FieldUniverses.arity,motive,FieldUniverses.constructors,
    List.map_map,Function.comp_def,minor]
  rfl

theorem signature : p.signature (group pick d) = p.signature d := by
  funext j
  simp only [Policy.signature,FieldUniverses.indices,count,FieldUniverses.arity,prefixTel,
    FieldUniverses.application]
  rfl

theorem rhs (m : Nat) (c : Constructor) :
    p.rhs (group pick d) m (annotate pick c) = p.rhs d m c := by
  simp only [Policy.rhs,FieldUniverses.arity,count,fields,prefixTel,recursive]
  simp only [annotate,FieldUniverses.length,FieldUniverses.calls]

theorem rules (j : Nat) : p.rules (group pick d) j = p.rules d j := by
  unfold Policy.rules
  split
  · rw [FieldUniverses.constructors,List.zipIdx_map,List.filter_map,List.map_map]
    simp only [Function.comp_def,Prod.map,id_eq,rhs]
    simp only [annotate,FieldUniverses.length]
  · rfl

theorem records (risk : Bool) : p.record (group pick d) risk = p.record d risk := by
  funext j
  rw [Policy.record,rec_name,signature,FieldUniverses.names,FieldUniverses.indices,FieldUniverses.arity,
    count,rules,Policy.record]
  rfl

theorem equation (m i : Nat) (c : Constructor) :
    p.equation (group pick d) m i (annotate pick c) = p.equation d m i c := by
  simp only [Policy.equation,FieldUniverses.arity,count,fields,prefixTel,operation,rhs,ctor]
  simp only [annotate,FieldUniverses.length]
  rfl


theorem major : Recursors.majorName (group pick d) = Recursors.majorName d := by
  funext i
  rw [Recursors.majorName,FieldUniverses.container,FieldUniverses.name,Recursors.majorName]

theorem tagged (risk : Bool) : p.tagged (group pick d) risk = p.tagged d risk := by
  unfold Policy.tagged
  split
  · rw [FieldUniverses.constructors,List.zipIdx_map,List.map_map]
    simp only [Function.comp_def,Prod.map,id_eq,major,equation]
  · rfl

theorem kTarget : Block.kTarget (group pick d) = Block.kTarget d := by
  rw [Block.kTarget,FieldUniverses.level,Block.kTarget]
  apply congrArg (Bool.and _)
  cases d with
  | mk U ps ts =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases ts with
      | cons => rfl
      | nil =>
        cases t with
        | mk n A is l cs cont =>
          cases cs with
          | nil => rfl
          | cons c cs =>
            cases cs with
            | cons => rfl
            | nil =>
              have same : (annotate pick c).fields.isEmpty = c.fields.isEmpty := by
                apply Bool.eq_iff_iff.mpr
                rw [List.isEmpty_iff_length_eq_zero,List.isEmpty_iff_length_eq_zero,annotate,FieldUniverses.length]
              exact same

theorem earlier (keep : (group pick d).largeElim = d.largeElim) (risk : Bool) :
    Block.recInfo (group pick d) risk = Block.recInfo d risk := by
  have policy : Recursors.inferred (group pick d) = Recursors.inferred d := by
    rw [Recursors.inferred,keep,kTarget,Recursors.inferred]
  funext i
  rw [← Recursors.record_eq,← Recursors.record_eq,policy,records]

def annotateRequest (r : Layout.Request) : Layout.Request := { r with d := group pick r.d }

variable {r : Layout.Request}

theorem revised (f : Features) (more : List Features)
    (base : r.base = Layout.data r.d r.isUnsafe)
    (input : r.explicit = some (f::more))
    (valid : Features.Declared (group pick r.d) (f::more))
    (recs : r.recs = (List.range r.d.ntypes).map ((Recursors.declared f).record r.d r.isUnsafe)) :
    Layout.Request.Matches .v438 (annotateRequest pick r) := by
  refine ⟨?_,f,more,input,valid,?_⟩
  · rw [annotateRequest,data]; exact base
  · simp only [annotateRequest,FieldUniverses.arity,records]
    exact recs

theorem legacy (source : Layout.Request.Matches .v436 r)
    (keep : (group pick r.d).largeElim = r.d.largeElim) :
    Layout.Request.Matches .v436 (annotateRequest pick r) := by
  refine ⟨?_,source.2.1,?_,?_⟩
  · rw [annotateRequest,data]; exact source.1
  · exact fun h => source.2.2.1 (List.map_eq_nil_iff.mp h)
  · simp only [annotateRequest,FieldUniverses.arity,earlier pick r.d keep]
    exact source.2.2.2

theorem same_tags (r : Layout.Request) :
    (annotateRequest pick r).tagged = r.tagged := by
  unfold Layout.Request.tagged
  cases h : r.explicit with
  | none => rw [annotateRequest]; simp only [h]
  | some fs =>
    rw [annotateRequest]; simp only [h]
    cases fs with
    | nil => rfl
    | cons a rest => exact tagged ..


theorem lookup (r : Layout.Request) :
    (annotateRequest pick r).lookup = r.lookup := by
  funext n
  unfold Layout.Request.lookup
  rw [annotateRequest,FieldUniverses.originals]
  simp only [group,← List.map_take,List.zip_map_left,List.find?_map,Option.map_map]
  rfl

theorem extend (r : Layout.Request) :
    (annotateRequest pick r).extend = r.extend := by
  funext prior n
  rw [Layout.Request.extend,lookup]
  rfl

theorem installed (r : Layout.Request) (t : Theory) :
    Revision.signature t (annotateRequest pick r) = Revision.signature t r := by
  rw [Revision.signature,extend]
  rfl

theorem incoming (r : Layout.Request) (t : Theory) :
    Revision.incoming t (annotateRequest pick r) = Revision.incoming t r := by
  funext origin df
  rw [Revision.incoming,extend,Layout.Request.active,same_tags]
  rfl

/-- Only under a fixed list of records and fixed features. The
permission to install those records must still be established. -/
theorem published (r : Layout.Request) (t : Theory) :
    addFamily t (annotateRequest pick r) = addFamily t r := by
  rw [addFamily,installed,incoming]
  rfl

end Mettapedia.Languages.Lean.Spec.FamilyRecords
