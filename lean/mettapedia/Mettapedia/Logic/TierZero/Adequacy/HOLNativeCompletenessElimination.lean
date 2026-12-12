module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessRules

/-! # Recognizing source equality directly in the native graph -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

private theorem type_bool_inv {v g d} (r : Roles v g) (src : TypeAt v g d Ty.bool) :
    g.types[d]? = some (.op g.ops.boolOp []) := by
  cases src with | op find row xs =>
    cases xs
    simpa [Option.some.inj (find.symm.trans r.boolean)] using row

private theorem closeApp {g : Graph} {id fn arg ret : Id} (h : Healthy g) (x : Closed g id ret)
    (key : keyAt? g id = some (.app fn arg)) :
    ∃ ft at', Nonempty (Closed g fn ft) ∧ Nonempty (Closed g arg at') ∧
      g.types[ft]? = some (.op g.ops.fnOp [at',ret]) := by
  have eq : x.key = .app fn arg := by simpa [keyAt?,x.row] using key
  obtain ⟨key0,row⟩ := x
  dsimp at eq
  subst key0
  have annotation := h.rows id _ row
  generalize z : (⟨.app fn arg,ret,0⟩ : TermNode) = node at annotation
  cases annotation <;> simp_all
  rename_i fn' arg' fnRow argRow dom cod left right types same live
  obtain ⟨k,d,ln⟩ := fnRow
  obtain ⟨k',d',rn⟩ := argRow
  simp_all
  have lzero : ln = 0 := by omega
  have rzero : rn = 0 := by omega
  exact ⟨d,⟨⟨k,by simpa [lzero] using left⟩⟩,d',⟨⟨k',by simpa [rzero] using right⟩⟩,types⟩

private theorem constType {g : Graph} {id c d rt : Id} (h : Healthy g) (x : Closed g id rt)
    (key : keyAt? g id = some (.const c d)) : rt = d := by
  have same : x.key = .const c d := by simpa [keyAt?,x.row] using key
  have ann := h.rows id _ x.row
  generalize z : (⟨x.key,rt,0⟩ : TermNode) = node at ann
  cases ann <;> simp_all

/-- On well-formed graphs, independent source recognition implies native
recognition and returns actual residents for both arms. -/
theorem dest_complete {v g root} {whole x y : CanonicalTerm} (h : Healthy g) (roles : Roles v g)
    (w : Resident v g root whole) (source : whole.destEquality? = some (x,y)) :
    ∃ l r, destEq? g root = some (l,r) ∧ Nonempty (Resident v g l x) ∧ Nonempty (Resident v g r y) := by
  obtain ⟨same,shape⟩ := (CanonicalTerm.destEquality?_eq_some_iff ..).mp source
  have e : Reads v g [] root (CanonicalTerm.equalityDB x.ty x.term y.term) := shape ▸ w.source
  cases e with | app rootKey first right =>
    rename_i halfId rightId
    cases first with | app firstKey sym left =>
      rename_i headId leftId
      cases sym with | const find symKey annotation =>
        rename_i headTy headSym
        obtain ⟨f,ra,⟨half⟩,⟨rightNode⟩,fty⟩ := closeApp h w.closed rootKey
        obtain ⟨outer,la,⟨atom⟩,⟨leftNode⟩,outerTy⟩ := closeApp h half firstKey
        obtain ⟨lty,m,srcOuter,lt,ms⟩ := annotation.arrow roles.fn
        obtain ⟨lty',bt,srcMid,lt',bt'⟩ := ms.arrow roles.fn
        have inty := constType h atom symKey
        have oa := Option.some.inj ((inty ▸ outerTy).symm.trans srcOuter)
        have eqf : f = m := (by simpa using oa : la = lty ∧ f = m).2
        have leq : la = lty := (by simpa using oa : la = lty ∧ f = m).1
        have ma := Option.some.inj ((eqf ▸ fty).symm.trans srcMid)
        have req : ra = lty' := (by simpa using ma : ra = lty' ∧ w.typeId = bt).1
        have beq : w.typeId = bt := (by simpa using ma : ra = lty' ∧ w.typeId = bt).2
        have dt := lt.unique h.canonical lt'
        have boolRow := type_bool_inv roles bt'
        have sym := Option.some.inj (find.symm.trans roles.equality)
        have atKey : atom.key = .const headTy headSym := by simpa [keyAt?,atom.row] using symKey
        have frKey : half.key = .app headId leftId := by simpa [keyAt?,half.row] using firstKey
        have rtKey : w.closed.key = .app halfId rightId := by simpa [keyAt?,w.closed.row] using rootKey
        refine ⟨_,_,?_,⟨⟨la,leftNode,leq.symm ▸ lt,left⟩⟩,⟨⟨ra,rightNode,req.symm ▸ (same ▸ lt'),right⟩⟩⟩
        have br : g.types[w.typeId]? = some (.op g.ops.boolOp []) := beq.symm ▸ boolRow
        have equal : la = ra := leq.trans (dt.trans req.symm)
        simp [destEq?,w.closed.row,half.row,atom.row,leftNode.row,rightNode.row,rtKey,frKey,atKey,sym,
          ← inty,outerTy,fty,br,equal,guard]

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
