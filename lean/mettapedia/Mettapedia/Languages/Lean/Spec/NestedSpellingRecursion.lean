module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingManifest
public import Mettapedia.Languages.Lean.Spec.NestedProjection
import Mettapedia.Languages.Lean.Spec.SignatureSupport

/-!
# A generated copy has a source occurrence

Even with spelling-sensitive lookup, a nonempty book requires a
recursive field in an original row. Otherwise the replacement pass
used no temporary name and the discovery pass issued no requests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling

open Lean4Lean Expr
open _root_.Lean (Name)

variable {E : Env} {src : InductDecl} {q : Book} {fuel k : Nat}
    {x : Term} {out : Expr}

def temporaries (q : Book) := (requests q).map Request.temporary

theorem inert (ok : visit E src (lookupKey E q) k x = .ok out)
    (clear : out.mentions (temporaries q) = false) :
    visit E src (assign E fuel) k x = pure out := by
  induction x generalizing k out with
  | app f a before after =>
    cases seen : query E src k (.app f a) with
    | error err => rw [visit,seen] at ok; cases ok
    | ok found =>
      cases found with
      | some o =>
        obtain ⟨_,n,entry,rfl⟩ := visit_hit seen ok
        have miss := ((mentions_appN ..).mp clear).1
        rw [mentions,List.any_eq_false] at miss
        have used : n ∈ temporaries q :=
          List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,entry,rfl⟩,rfl⟩
        exact (miss n used (nameEqB_iff.mpr rfl)).elim
      | none =>
        rw [visit,seen] at ok ⊢
        simp only [bind_ok,pure_ok] at ok
        obtain ⟨a,ha,b,hb,rfl⟩ := ok
        rw [mentions,Bool.or_eq_false_iff] at clear
        simp [before ha clear.1,after hb clear.2]
  | lam _ _ _ l r | forallE _ _ _ l r =>
    rw [visit] at ok ⊢
    simp only [bind_ok,pure_ok] at ok
    obtain ⟨a,ha,b,hb,rfl⟩ := ok
    rw [mentions,Bool.or_eq_false_iff] at clear
    simp [l ha clear.1,r hb clear.2]
  | letE _ _ _ _ _ l m r =>
    rw [visit] at ok ⊢
    simp only [bind_ok,pure_ok] at ok
    obtain ⟨a,ha,v,hv,b,hb,rfl⟩ := ok
    simp only [mentions,Bool.or_eq_false_iff] at clear
    simp [l ha clear.1.1,m hv clear.1.2,r hb clear.2]
  | proj _ _ _ ih =>
    rw [visit] at ok ⊢
    simp only [bind_ok,pure_ok] at ok
    obtain ⟨e,he,rfl⟩ := ok
    simp [ih he clear]
  | mdata _ _ ih => exact ih ok clear
  | bvar | const | sort | lit =>
    rw [visit] at ok ⊢
    cases pure_ok.mp ok
    rfl

theorem no_entries {xs : List Term}
    (free : ∀ t ∈ xs, ∃ e, visit E src (lookupKey E q) 0 t = .ok e ∧
      e.mentions (temporaries q) = false) : track E src fuel xs {} = .ok {} := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨e,hit,clear⟩ := free y List.mem_cons_self
    rw [track,inert hit clear,StateT.run_pure]
    exact ih fun t h => free t (.tail _ h)

theorem Reader.Printed.quiet {s : Reader} {r : Row} {t : Telescope} {c : Constructor}
    (page : s.Printed r t x c)
    (names : s.names.drop s.src.ntypes = temporaries s.book)
    (before : r.name ∉ temporaries s.book) (empty : InductDecl.recFields c.fields = []) :
    (ctorBody s.src r.name c).mentions (temporaries s.book) = false := by
  apply SignatureSupport.telescope.mpr
  constructor
  · intro A mem
    obtain ⟨f,m,rfl⟩ := List.mem_map.mp mem
    rw [← names]
    apply page.ordinary f m
    cases how : f.kind with
    | nonrecursive => rfl
    | recursive xs j is =>
      obtain ⟨i,pos⟩ := List.mem_iff_getElem?.mp m
      have present : (i,xs,j,is) ∈ InductDecl.recFields c.fields :=
        List.mem_filterMap.mpr ⟨(f,i),List.mk_mem_zipIdx_iff_getElem?.mpr pos,by simp [how]⟩
      rw [empty] at present
      contradiction
  · apply (mentions_appN ..).mpr
    constructor
    · rw [mentions,List.any_eq_false]
      exact fun _ mem eq => before (nameEqB_iff.mp eq ▸ mem)
    · apply SignatureSupport.append (SignatureSupport.vars _ _ _)
      intro a mem
      rw [← names]
      exact mentions_mono (fun _ m => List.mem_of_mem_drop m) (page.indices a mem)

namespace Realized

variable {input : Input} {b : Batch} {ext : Bool} {safety : _root_.Lean.DefinitionSafety}
    {eqL : List Equation} {pg : ProjGuardPolicy} {p : Expansion}
    (h : Realized input E src fuel ext safety eqL pg p b)
include h

theorem private_names {n} (used : n ∈ temporaries b.book) : reservedName n = true := by
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp used
  obtain ⟨d,_,ok⟩ := (mapM_ok.mp h.toPrepared.loaded).forall_exists_l r mem
  rw [← (load_sound ok).2.1]
  exact (load_sound ok).2.2.temporary

theorem first_body {xs : List Term} (read : input.first src (declaredBodies src) = .ok xs)
    (member : x ∈ xs) :
    ∃ script ∈ b.first, x ∈ script.bodies ∧ script.row.name ∉ temporaries b.book := by
  obtain ⟨ctor,site,raw⟩ := (mapM_ok.mp read).forall_exists_r x member
  obtain ⟨row,atRow,belongs⟩ := List.mem_flatMap.mp site
  obtain ⟨ty,own,rfl⟩ := List.mem_map.mp atRow
  obtain ⟨script,slot,head,bodies⟩ := h.stated.forall_exists_l ty own
  rw [head] at bodies
  obtain ⟨term,here,issued⟩ := (mapM_ok.mp bodies).forall_exists_l ctor belongs
  obtain rfl := Except.ok.inj (issued.symm.trans raw)
  refine ⟨script,slot,here,?_⟩
  rw [head]
  exact fun bad => Bool.false_ne_true
    ((h.source.2.2.1 ty own).1.symm.trans (h.private_names bad))

theorem original_recursive (nested : 0 < p.copies.length) :
    ∃ dc ∈ p.auxiliary.ctors, dc.1 < src.ntypes ∧ InductDecl.recFields dc.2.fields ≠ [] := by
  apply Classical.byContradiction
  intro absent
  have issued := h.issued
  unfold discover at issued
  obtain ⟨xs,read,rest⟩ := bind_ok.mp issued
  have idle : track E src fuel xs {} = .ok {} := by
    apply no_entries (q := b.book)
    intro x member
    obtain ⟨script,slot,atBody,publicName⟩ := h.first_body read member
    obtain ⟨ty,atType,row⟩ := h.split.1.forall_exists_l script slot
    obtain ⟨t,_,c,whereAt,printed⟩ := row.selected x atBody
    obtain ⟨i,index⟩ := List.mem_iff_getElem?.mp atType
    rw [List.getElem?_take] at index
    split at index
    · rename_i inside
      have member : (i,c) ∈ p.auxiliary.ctors := InductDecl.mem_ctors.mpr ⟨ty,index,whereAt⟩
      have empty : InductDecl.recFields c.fields = [] :=
        Classical.byContradiction fun nonempty => absent ⟨_,member,inside,nonempty⟩
      refine ⟨_,printed.selected,printed.quiet ?_ publicName empty⟩
      change ((inputs src b.loaded).map Row.name).drop src.ntypes = temporaries b.book
      rw [h.toPrepared.names,InductDecl.ntypes,← List.length_map (f := InductiveType.name),
        List.drop_left]
      rfl
    · contradiction
  rw [idle] at rest
  have finished : finish input E src fuel fuel 0 {} = .ok {} := by cases fuel <;> rfl
  have none : ({} : Book) = b.book := Except.ok.inj (finished.symm.trans rest)
  rw [h.positions,← none] at nested
  exact Nat.lt_irrefl 0 nested

theorem recursive (nested : 0 < p.copies.length) : recursiveB p.auxiliary := by
  obtain ⟨item,present,_,nonempty⟩ := h.original_recursive nested
  exact (recursive_iff _).mpr ⟨item,present,nonempty⟩

end Realized

end Mettapedia.Languages.Lean.Spec.Nested.Spelling
