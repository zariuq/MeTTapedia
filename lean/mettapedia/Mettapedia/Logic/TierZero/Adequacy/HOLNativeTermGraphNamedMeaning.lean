module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamed


@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight

theorem NamedAt.later (h : NamedAt τ κ g i t) (ext : Extends g out)
    (names : ∀ (k : Id) (n : NamedNode), g.named[k]? = some n → out.named[k]? = some n) :
    NamedAt τ κ out i t := by
  induction h with
  | var r live => exact .var (names _ _ r) (lt_of_lt_of_le live ext.types_size_le)
  | const r live => exact .const (names _ _ r) (lt_of_lt_of_le live ext.types_size_le)
  | app r _ _ fn arg => exact .app (names _ _ r) fn arg
  | abs r live _ body => exact .abs (names _ _ r) (lt_of_lt_of_le live ext.types_size_le) body

/-- Adding an outer named binder to an already locally bound source tree is
exactly free-variable closing on its canonical form. -/
theorem close_named (t : SourceTerm) (inner : List SourceVar) (v : SourceVar) :
    DBTerm.closeFreeAt v inner.length (t.toDB inner) = t.toDB (inner ++ [v]) := by
  cases t with
  | const sym ty => simp [SourceTerm.toDB,DBTerm.closeFreeAt]
  | var name ty =>
    let w : SourceVar := ⟨name,ty⟩
    simp only [SourceTerm.toDB]
    change DBTerm.closeFreeAt v inner.length
      (match boundIndex w inner with | some k => .bound k | none => .free w) =
        (match boundIndex w (inner++[v]) with | some k => .bound k | none => .free w)
    rw [boundIndex_append_last]
    cases boundIndex w inner with
    | some k => simp [DBTerm.closeFreeAt]
    | none =>
      by_cases eq : w = v
      · simp [eq]
      · simp [eq,Ne.symm eq,DBTerm.closeFreeAt]
  | app f a =>
    simp [SourceTerm.toDB,DBTerm.closeFreeAt, close_named f,close_named a]
  | abs n ty b =>
    simp only [SourceTerm.toDB,DBTerm.closeFreeAt]
    congr 1
    exact close_named b (⟨n,ty⟩::inner) v
termination_by sizeOf t

def NamedWF (g : Graph) (τ : Id → Ty) (κ : Id → Const) : Prop :=
  ∀ i r, g.named[i]? = some r →
    ∃ t, NamedAt τ κ g i t ∧ TermAt τ κ g r.term (t.toDB [])

theorem empty_named (ops : Builtins) : NamedWF {ops := ops} τ κ := by
  intro i r read; simp at read

inductive NamedForm (g : Graph) (τ : Id → Ty) (κ : Id → Const) : NamedKey → SourceTerm → Prop where
  | var (valid : t < g.types.size) : NamedForm g τ κ (.var n t) (.var n (τ t))
  | const (valid : t < g.types.size) : NamedForm g τ κ (.const c t) (.const (κ c) (τ t))
  | app (fn : NamedAt τ κ g f ft) (arg : NamedAt τ κ g a at') : NamedForm g τ κ (.app f a) (.app ft at')
  | abs (valid : t < g.types.size) (body : NamedAt τ κ g b bt) :
    NamedForm g τ κ (.abs n t b) (.abs n (τ t) bt)

theorem compileNamed_sound (ok : compileNamed g k = some (h,i)) (wf : NamedWF g τ κ)
    (faithful : FaithfulTypes g τ) :
    Extends g h ∧ ∃ t, NamedForm g τ κ k t ∧ TermAt τ κ h i (t.toDB []) := by
  cases k with
  | var name ty =>
    obtain ⟨ext,key⟩ := mkFree_result ok
    obtain ⟨_,yes,_⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨ext,_,.var (by simpa [guard] using yes),?_⟩
    simpa [SourceTerm.toDB,boundIndex] using (TermAt.free (τ := τ) (κ := κ) key)
  | const symbol ty =>
    obtain ⟨ext,key⟩ := mkConst_result ok
    obtain ⟨_,yes,_⟩ := Option.bind_eq_some_iff.mp ok
    refine ⟨ext,_,.const (by simpa [guard] using yes),?_⟩
    simpa [SourceTerm.toDB] using (TermAt.const (τ := τ) (κ := κ) key)
  | app f a =>
    obtain ⟨fn,hf,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨arg,ha,app⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨ft,ns,ls⟩ := wf f fn hf
    obtain ⟨at',na,la⟩ := wf a arg ha
    refine ⟨(mkApp_result app).1,_,.app ns na,?_⟩
    simpa [SourceTerm.toDB] using mkApp_correct app ls la
  | abs n ty b =>
    obtain ⟨body,hb,ab⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp ab
    obtain ⟨v,hv,_⟩ := Option.bind_eq_some_iff.mp rest
    have live : ty < g.types.size := by by_contra! bad; simp [closeBody,Nat.not_lt.mpr bad] at hv
    obtain ⟨bt,nb,read⟩ := wf b body hb
    refine ⟨abstract_extends ab,_,.abs live nb,?_⟩
    have eq := close_named bt [] ⟨n,τ ty⟩
    simp only [List.length_nil,List.nil_append] at eq
    simpa only [SourceTerm.toDB,eq] using abstract_correct ab faithful read

private theorem origin [DecidableEq β] (key : α → β) (rows : Array α) (x : α)
    {i : Nat} {y : α} (at' : (internBy key rows x).1[i]? = some y) :
    rows[i]? = some y ∨ y = x := by
  unfold internBy at at'
  split at at'
  · exact Or.inl at'
  · by_cases eq : i = rows.size
    · subst i; exact Or.inr (by simpa [eq_comm] using at')
    · exact Or.inl (by simpa [Array.getElem?_push,eq] using at')

/-- Installing an actual named row preserves agreement of its cached canonical
ID with OpenTheory name erasure. Named and canonical graph histories can share
different vertices. -/
theorem pushNamed_sound (ok : pushNamed g k = some (out,i)) (wf : NamedWF g τ κ)
    (faithful : FaithfulTypes g τ) : NamedWF out τ κ := by
  obtain ⟨⟨next,root⟩,built,done⟩ := Option.bind_eq_some_iff.mp ok
  have finish := Option.some.inj done
  obtain ⟨ext,t,form,meaning⟩ := compileNamed_sound built wf faithful
  let final := (putNamed {next with named := g.named} k root).1
  have e : Extends next final := ⟨rfl,id,id⟩
  have e0 := ext.trans e
  have names : ∀ (j : Id) r, g.named[j]? = some r → final.named[j]? = some r :=
    fun _ _ had => internBy_retains NamedNode.key g.named ⟨k,root⟩ had
  change NamedWF (out) τ κ
  have fout : final = out := congrArg Prod.fst finish
  rw [← fout]
  intro j r stored
  rcases origin NamedNode.key g.named ⟨k,root⟩ stored with old | new
  · obtain ⟨source,nt,ct⟩ := wf _ _ old
    exact ⟨source,nt.later e0 names,ct.later e0⟩
  · subst r
    refine ⟨t,?_,meaning.later e⟩
    cases form with
    | var live => exact .var stored (lt_of_lt_of_le live e0.types_size_le)
    | const live => exact .const stored (lt_of_lt_of_le live e0.types_size_le)
    | app f a => exact .app stored (f.later e0 names) (a.later e0 names)
    | abs live b => exact .abs stored (lt_of_lt_of_le live e0.types_size_le) (b.later e0 names)

theorem NamedAt.unique (h : NamedAt τ κ g i t) (h' : NamedAt τ κ g i t') : t = t' := by
  induction h generalizing t' with
  | var r _ => cases h' <;> simp_all
  | const r _ => cases h' <;> simp_all
  | app r _ _ ihf iha => cases h' <;> simp_all; solve_by_elim
  | abs r _ _ ih => cases h' <;> simp_all; solve_by_elim

/-- A successful native BETA returns the exact canonical redex and the canonical
body at the original lexical level. Opening the redex according to OpenTheory
gives exactly that body, including in the presence of nested shadowing. -/
theorem betaNamed_result (wf : NamedWF g τ κ) (ok : betaNamed? g i = some (redex,reduct)) :
    ∃ (name : Name) (ty : Ty) (body : SourceTerm),
      NamedAt τ κ g i (.app (.abs name ty body) (.var name ty)) ∧
      TermAt τ κ g redex ((SourceTerm.app (.abs name ty body) (.var name ty)).toDB []) ∧
      TermAt τ κ g reduct (body.toDB []) ∧
      DBTerm.instantiateAt (.free ⟨name,ty⟩) 0 (body.toDB [⟨name,ty⟩]) = body.toDB [] := by
  unfold betaNamed? at ok
  obtain ⟨⟨k,r⟩,root,rest⟩ := Option.bind_eq_some_iff.mp ok
  cases k <;> try contradiction
  case app f a =>
    obtain ⟨⟨fk,fc⟩,fn,rest⟩ := Option.bind_eq_some_iff.mp rest
    cases fk <;> try contradiction
    case abs n t b =>
      obtain ⟨⟨ak,ac⟩,arg,rest⟩ := Option.bind_eq_some_iff.mp rest
      cases ak <;> try contradiction
      case var m u =>
        obtain ⟨_,guarded,guardTail⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨rfl,rfl⟩ : n = m ∧ t = u := by simpa [guard] using guarded
        obtain ⟨bodyRow,bodyRead,done⟩ := Option.bind_eq_some_iff.mp guardTail
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done)
        obtain ⟨source,realBody,canonBody⟩ := wf b _ bodyRead
        obtain ⟨argSource,argWitness,_⟩ := wf a _ arg
        have live : t < g.types.size := by cases argWitness <;> simp_all
        have whole := NamedAt.app root (NamedAt.abs fn live realBody) (NamedAt.var arg live)
        obtain ⟨sourceRoot,src,canon⟩ := wf i _ root
        exact ⟨_,_,source,whole,(src.unique whole) ▸ canon,canonBody,source.instantiateAt_toDB_singleton _⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
