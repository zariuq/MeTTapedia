module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeSubstitution
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessStore
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphCheck

/-! Totality of the actual graph type-instantiation sweep on reachable
chronological rows. A repeated child always maps to the same allocated ID. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeTotal
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeCompleteness
open HOLNativeInference HOLNativeInference.TypeInstantiation

private theorem typeRow {g : Graph} (checked : checkTypeKeys g = true) (atI : g.types[i]? = some k) :
    typeRowOK g.ops i k = true := by
  have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checked).2 i
    (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp atI).1)
  simpa [atI] using good

theorem typeMask_total {g : Graph} {live : Array Bool} (healthy : Healthy g)
    (checked : checkTypeKeys g = true) :
    ∃ mask, typeMask g live = some mask := by
  apply Option.isSome_iff_exists.mp
  apply (HOLNativeReachable.compute_accepts_iff ..).mpr
  refine ⟨(· < g.types.size),?_,?_⟩
  · intro j hj
    obtain ⟨⟨row,i⟩,atI,part⟩ := List.mem_flatMap.mp hj
    have read : g.terms[i]? = some row := by
      simpa using List.mk_mem_zipIdx_iff_getElem?.mp (List.mem_reverse.mp atI)
    have h := healthy.rows i row read
    have bound := type_live h
    change j ∈ (if live[i]?.getD false then (match row.key with
      | .lam d _ => [d,row.ty] | _ => [row.ty]) else []) at part
    split at part <;> try contradiction
    have lo : j < g.types.size := by
      cases h with
      | lam d b ty atB func =>
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at part
        rcases part with rfl | rfl
        · exact lt_trans (checkTypeKeys_order checked _ _ _ func _ List.mem_cons_self) bound
        · exact bound
      | _ => simp at part; subst j; exact bound
    exact ⟨lo,lo⟩
  · intro i bound j mem
    have rd := Array.getElem?_eq_getElem bound
    cases shape : g.types[i] with
    | var n => simp [typeChildren,rd,shape] at mem
    | op c args =>
      have atI := rd.trans (congrArg some shape)
      have lo := checkTypeKeys_order checked i c args atI j (by simpa [typeChildren,atI] using mem)
      exact ⟨lo,lt_trans lo bound⟩

theorem typeMask_covers {g : Graph} {live mask : Array Bool} (marked : typeMask g live = some mask)
    (active : HOLNativeReachable.Seen live i) (read : g.terms[i]? = some row) :
    HOLNativeReachable.Seen mask row.ty ∧
      ∀ d b, row.key = .lam d b → HOLNativeReachable.Seen mask d := by
  have chosen := (HOLNativeReachable.compute_spec marked).2.1
  have member : (row,i) ∈ g.terms.toList.zipIdx.reverse := by
    exact List.mem_reverse.mpr (List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using read))
  have yes : live[i]?.getD false = true := active
  constructor
  · apply chosen; apply List.mem_flatMap.mpr; refine ⟨(row,i),member,?_⟩
    cases e : row.key <;> simp [yes,e]
  · intro d b e; apply chosen; apply List.mem_flatMap.mpr
    exact ⟨(row,i),member,by simp [e,yes]⟩

/-- Structural lookup of each transformed operator and its argument addresses. -/
structure Image (src out : Graph) (ids : Array (Option Id)) (i j : Id) : Prop where
  live : j < out.types.size
  operator : ∀ k xs, src.types[i]? = some (.op k xs) →
    ∃ ys, xs.mapM (mapped ids) = some ys ∧ out.types[j]? = some (.op k ys)

private theorem push_map {ids : Array (Option Id)} (x : Option Id)
    (ok : mapped ids i = some j) : mapped (ids.push x) i = some j := by
  have hit := (mapped_iff ..).mp ok
  have lt := (Array.getElem?_eq_some_iff.mp hit).1
  apply (mapped_iff ..).mpr
  rw [Array.getElem?_push_lt lt]
  exact congrArg some (Array.getElem?_eq_some_iff.mp hit).2

private theorem map_later {f g : Id → Option Id} (move : ∀ i j, f i = some j → g i = some j)
    (xs ys : List Id) (ok : xs.mapM f = some ys) : xs.mapM g = some ys := by
  induction xs generalizing ys with
  | nil => exact ok
  | cons x xs ih =>
    obtain ⟨j,r,js,more,rfl⟩ := (by simpa [List.mapM_cons,Option.bind_eq_some_iff] using ok)
    simp [List.mapM_cons,move _ _ r,ih _ more]

private theorem Image.later (h : Image src out ids i j) (ext : Extends out next) (x : Option Id) :
    Image src next (ids.push x) i j where
  live := lt_of_lt_of_le h.live ext.types_size_le
  operator k xs rd := by
    obtain ⟨ys,seen,atTarget⟩ := h.operator k xs rd
    exact ⟨ys,map_later (fun _ _ => push_map x) _ _ seen,ext.types atTarget⟩

structure TypePrefix (src : Graph) (es : Maplets) (keep : Array Bool) (m : Ledger src (TyImage es)) : Prop where
  healthy : Healthy m.graph
  keys : checkTypeKeys m.graph = true
  mappedRow : ∀ i < m.ids.size, HOLNativeReachable.Seen keep i → ∃ j,
    mapped m.ids i = some j ∧ Image src m.graph m.ids i j

theorem gather_args {P : Id → Prop} {f : Id → Option Id} {xs : List Id} (all : ∀ i ∈ xs, ∃ j, f i = some j ∧ P j) :
    ∃ ys, xs.mapM f = some ys ∧ ys.length = xs.length ∧ ∀ j ∈ ys, P j := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨j,atJ,pj⟩ := all x List.mem_cons_self
    obtain ⟨ys,ok,len,good⟩ := ih (fun i m => all i (List.mem_cons_of_mem _ m))
    exact ⟨j::ys,by simp [List.mapM_cons,atJ,ok],by simp [len],by simpa using And.intro pj good⟩

private theorem first_live {g : Graph} (valid : validTypeMap g es = true) {name : Name}
    (found : firstType g es name = some j) : j < g.types.size := by
  obtain ⟨⟨value,key⟩,mem,hit⟩ := List.exists_of_findSome?_eq_some found
  have bound := List.all_eq_true.mp valid (value,key) mem
  obtain ⟨ty,_,tail⟩ := Option.bind_eq_some_iff.mp hit
  split at tail <;> try contradiction
  obtain ⟨_,_,end'⟩ := Option.bind_eq_some_iff.mp tail
  cases Option.some.inj end'
  exact (Bool.and_eq_true_iff.mp bound).1 |> of_decide_eq_true

private theorem written {g : Graph} (h : Healthy g) (valid : typeKeyOK g k = true) (keys : checkTypeKeys g = true) (i : Id) :
    ∃ w, TypeInstantiation.writeType g i k = some w ∧ Healthy w.graph ∧ checkTypeKeys w.graph = true := by
  unfold TypeInstantiation.writeType
  split
  · exact ⟨_,rfl,h,keys⟩
  · have mk : mkType g k = some (putType g k) := by simp [mkType,valid]
    split
    · rename_i no
      rw [mk] at no; contradiction
    · rename_i out j done
      cases Option.some.inj (done.symm.trans mk)
      exact ⟨_,rfl,h.putType k,typeKeys_put h.canonical keys valid⟩

private theorem add (m : Ledger src (TyImage es)) (inv : TypePrefix src es keep m) (g' : Graph) (j : Id)
    (e : Extends m.graph g') (wrote : Interns m.graph g') (move action)
    (healthy : Healthy g') (keys : checkTypeKeys g' = true) (here : Image src g' (m.ids.push (some j)) m.ids.size j) :
    TypePrefix src es keep (m.publish g' j e wrote move action) := by
  refine ⟨healthy,keys,?_⟩
  intro i lt seen
  change i < (m.ids.push (some j)).size at lt
  by_cases last : i = m.ids.size
  · subst i; exact ⟨j,(mapped_iff ..).mpr Array.getElem?_push_size,here⟩
  · obtain ⟨k,read,rel⟩ := inv.mappedRow i (by simp only [Array.size_push] at lt; omega) seen
    exact ⟨k,push_map _ read,rel.later e _⟩

private theorem one (src : Graph) (es : Maplets) (valid : validTypeMap src es = true)
    (keep : Array Bool) (closed : ∀ i, HOLNativeReachable.Seen keep i → ∀ j ∈ typeChildren src i, j < i ∧ HOLNativeReachable.Seen keep j)
    (keys : checkTypeKeys src = true) (m : Ledger src (TyImage es)) (inv : TypePrefix src es keep m)
    (active : HOLNativeReachable.Seen keep m.ids.size) (bound : m.ids.size < src.types.size) :
    ∃ next, oneType src es valid m = some next ∧ next.ids.size = m.ids.size+1 ∧ TypePrefix src es keep next := by
  unfold oneType
  split
  · rename_i missing
    exact False.elim ((Array.getElem?_eq_none_iff.mp missing).not_gt bound)
  · rename_i n seen
    let j := (firstType src es n).getD m.ids.size
    have live : j < m.graph.types.size := by
      have base : j < src.types.size := by
        cases f : firstType src es n with
        | none => simpa [j,f] using bound
        | some y => simpa [j,f] using first_live valid f
      exact lt_of_lt_of_le base m.extendsGraph.types_size_le
    refine ⟨_,rfl,by simp [Ledger.publish],?_⟩
    exact add m inv _ _ _ _ _ _ inv.healthy inv.keys ⟨live,by simp [seen]⟩
  · rename_i k xs seen
    obtain ⟨ys,ysOK,len,childrenLive⟩ := gather_args (f := mapped m.ids) (xs := xs) (P := fun j => j < m.graph.types.size)
      (fun child mem => by
        have h := closed _ active child (by simpa [typeChildren,seen] using mem)
        obtain ⟨out,atOut,img⟩ := inv.mappedRow child h.1 h.2
        exact ⟨out,atOut,img.live⟩)
    have sourceOK := typeRow keys seen
    simp only [typeRowOK,Bool.and_eq_true] at sourceOK
    obtain ⟨⟨_,fn⟩,bool⟩ := sourceOK
    have empty : ys.isEmpty = xs.isEmpty := Bool.eq_iff_iff.mpr (by simp only [List.isEmpty_iff_length_eq_zero,len])
    have targetOK : typeKeyOK m.graph (.op k ys) = true := by
      simp only [typeKeyOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
      exact ⟨⟨childrenLive,by simpa [← m.extendsGraph.ops,len] using fn⟩,by simpa [← m.extendsGraph.ops,empty] using bool⟩
    obtain ⟨w,ok,good,keysOut⟩ := written inv.healthy targetOK inv.keys m.ids.size
    split
    · rename_i miss; rw [ysOK] at miss; contradiction
    · rename_i result atResult
      cases Option.some.inj (atResult.symm.trans ysOK)
      simp only [ok,bind,Option.bind_some,pure]
      refine ⟨_,rfl,by simp [Ledger.publish],?_⟩
      exact add m inv w.graph w.id _ _ _ _ good keysOut
        ⟨(Array.getElem?_eq_some_iff.mp w.row).1,by
          intro c args atSource
          obtain ⟨rfl,rfl⟩ := TyKey.op.inj (Option.some.inj (seen.symm.trans atSource))
          exact ⟨ys,map_later (fun _ _ => push_map _) _ _ ysOK,w.row⟩⟩

private theorem process (src : Graph) (es : Maplets) (valid : validTypeMap src es = true)
    (keep : Array Bool) (closed : ∀ i, HOLNativeReachable.Seen keep i → ∀ j ∈ typeChildren src i, j < i ∧ HOLNativeReachable.Seen keep j)
    (keys : checkTypeKeys src = true) (fuel : Nat) (m : Ledger src (TyImage es))
    (inv : TypePrefix src es keep m) (limit : m.ids.size + fuel = src.types.size) :
    ∃ out, typeRows src es valid keep fuel m = some out ∧ out.ids.size = src.types.size ∧ TypePrefix src es keep out := by
  induction fuel generalizing m with
  | zero => exact ⟨m,rfl,by simpa using limit,inv⟩
  | succ fuel ih =>
    by_cases active : HOLNativeReachable.Seen keep m.ids.size
    · obtain ⟨next,ok,size,ready⟩ := one src es valid keep closed keys m inv active (by omega)
      obtain ⟨out,run,final,healthy⟩ := ih next ready (by omega)
      exact ⟨out,by simpa [typeRows,show keep[m.ids.size]?.getD false = true from active,ok] using run,final,healthy⟩
    · have skip : TypePrefix src es keep m.skip := by
        refine ⟨inv.healthy,inv.keys,?_⟩
        intro i lt reach
        change i < (m.ids.push none).size at lt
        by_cases last : i = m.ids.size
        · exact False.elim (active (last ▸ reach))
        · have lo : i < m.ids.size := by simp only [Array.size_push] at lt; omega
          obtain ⟨j,r,hj⟩ := inv.mappedRow i lo reach
          exact ⟨j,push_map _ r,hj.later (.refl _) _⟩
      obtain ⟨out,run,final,healthy⟩ := ih m.skip skip (by simp only [Ledger.skip,Array.size_push]; omega)
      exact ⟨out,by simpa [typeRows,Bool.eq_false_iff.mpr active] using run,final,healthy⟩

theorem types_total {src : Graph} (healthy : Healthy src) (keys : checkTypeKeys src = true)
    (es : Maplets) (valid : validTypeMap src es = true) {live keep : Array Bool}
    (marked : typeMask src live = some keep) :
    ∃ out, types src es keep = some out ∧ out.ids.size = src.types.size ∧ TypePrefix src es keep out := by
  have inv : TypePrefix src es keep (Ledger.empty src (TyImage es)) := ⟨healthy,keys,by simp [Ledger.empty]⟩
  obtain ⟨out,run,sz,props⟩ := process src es valid keep (HOLNativeReachable.compute_spec marked).2.2 keys
    src.types.size _ inv (by simp [Ledger.empty])
  exact ⟨out,by simpa [types,valid] using run,sz,props⟩

#print axioms types_total

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeTotal
