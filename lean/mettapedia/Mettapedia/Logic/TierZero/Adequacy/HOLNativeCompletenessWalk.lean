import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessEquality
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceTransformData
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphBinding
import Batteries.Tactic.OpenPrivate

/-! # Totality of the native memoized higher-order abstraction traversal

The proof follows the actual memo table indexed by physical source address
and lexical depth. Every visit preserves the result type; existing loose
indices survive, and the newly bound variable contributes at most depth+1.
-/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory HOLNativeCompleteness HOLNativeInference
open private walk Work Work.graph Work.fromSource Work.memo Work.grow Work.record Memo Memo.rows Memo.read Memo.add
  Visit Visit.state Visit.id Visit.grows Visit.ok Visit.prepend done beginWork Transformation Transformation.later atHere atApp atLam
  from Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphBinding

private def Fits (src dst : Graph) (i depth j : Id) : Prop :=
  ∀ n, src.terms[i]? = some n → ∃ r, dst.terms[j]? = some r ∧ r.ty = n.ty ∧ r.need ≤ max n.need (depth+1)

private theorem Fits.self (e : Extends src out) : Fits src out i d i :=
  fun n read => ⟨n,e.terms read,rfl,Nat.le_max_left ..⟩

private theorem Fits.later (h : Fits src dst i d j) (e : Extends dst out) : Fits src out i d j := by
  intro n read; obtain ⟨r,rr,t,need⟩ := h n read
  exact ⟨r,e.terms rr,t,need⟩

private theorem Fits.of_rows {src dst : Graph} {n r : TermNode} {i d j : Id}
    (l : src.terms[i]? = some n) (rr : dst.terms[j]? = some r)
    (ty : r.ty = n.ty) (need : r.need ≤ max n.need (d+1)) : Fits src dst i d j := by
  intro node row
  cases Option.some.inj (l.symm.trans row)
  exact ⟨_,rr,ty,need⟩

private structure WorkValid (s : Work src name ty) : Prop where
  graph : Healthy (Work.graph s)
  hits : ∀ i d j, Memo.read (Work.memo s) i d = some j → Fits src (Work.graph s) i d j

private theorem WorkValid.grow {s : Work src name ty} (h : WorkValid s) {out : Graph} (e : Extends (Work.graph s) out)
    (w : Interns (Work.graph s) out) (hout : Healthy out) : WorkValid (Work.grow s out e w) :=
  ⟨hout,fun i d j hit => (h.hits i d j hit).later e⟩

private theorem WorkValid.record {s : Work src name ty} (h : WorkValid s) {i d j : Id}
    (ok : Transformation src (Work.graph s) name ty i d j) (r : Fits src (Work.graph s) i d j) :
    WorkValid (Work.record s i d j ok) := by
  refine ⟨h.graph,?_⟩
  intro p q id hit
  change Memo.read (Memo.add (Work.memo s) i d j) p q = some id at hit
  by_cases same : i = p
  · subst p
    cases row : (Memo.rows (Work.memo s))[i]? with
    | none => simp [Memo.add,Memo.read,Array.getElem?_modify,row] at hit
    | some cells =>
      by_cases depth : q = d
      · subst q; have eq : j = id := by simpa [Memo.add,Memo.read,Array.getElem?_modify,row] using hit
        exact eq ▸ r
      · apply h.hits
        have distinct : (q == d) = false := beq_eq_false_iff_ne.mpr depth
        simpa [Memo.add,Memo.read,Array.getElem?_modify,row,List.lookup_cons,distinct] using hit
  · apply h.hits
    simpa [Memo.add,Memo.read,Array.getElem?_modify,same] using hit

private theorem beginValid (h : Healthy src) : WorkValid (beginWork src name ty) := by
  refine ⟨h,?_⟩
  intro i d j hit
  by_cases found : i < src.terms.size <;> simp [beginWork,Memo.read,found] at hit

private theorem visitDone {s : Work src name ty} (h : WorkValid s) (ok : Transformation src (Work.graph s) name ty i d j)
    (fits : Fits src (Work.graph s) i d j) :
    WorkValid (Visit.state (done s i d j ok)) ∧ Fits src (Work.graph (Visit.state (done s i d j ok))) i d (Visit.id (done s i d j ok)) :=
  ⟨h.record ok fits,fits⟩

private theorem oldFree (an : Annotated g n) (key : n.key = .free name ty) : n.ty = ty ∧ ty < g.types.size := by
  cases an <;> simp_all

private theorem oldApp (an : Annotated g n) (key : n.key = .app f a) :
    ∃ (l r : TermNode), g.terms[f]? = some l ∧ g.terms[a]? = some r ∧
      g.types[l.ty]? = some (.op g.ops.fnOp [r.ty,n.ty]) ∧ n.need = max l.need r.need ∧ n.ty < g.types.size := by
  cases an <;> simp_all

private theorem oldLam (an : Annotated g n) (key : n.key = .lam dom b) :
    ∃ r : TermNode, g.terms[b]? = some r ∧ g.types[n.ty]? = some (.op g.ops.fnOp [dom,r.ty]) ∧ n.need = r.need-1 := by
  cases an <;> simp_all

private theorem childEarlier {src : Graph} {i : Id} {n : TermNode} (older : ∀ i j, j ∈ termChildren src i → j < i)
    (read : src.terms[i]? = some n) :
    (∀ f a, n.key = .app f a → f < i ∧ a < i) ∧ (∀ d b, n.key = .lam d b → b < i) := by
  constructor
  · intro f a k
    obtain ⟨key,ty,need⟩ := n; cases k
    exact ⟨older i f (by simp [termChildren,read]),older i a (by simp [termChildren,read])⟩
  · intro d b k
    obtain ⟨key,ty,need⟩ := n; cases k
    exact older i b (by simp [termChildren,read])

private theorem walkTotal (src : Graph) (hsrc : Healthy src) (older : ∀ i j, j ∈ termChildren src i → j < i)
    (name : Name) (ty : Id) (live : ty < src.types.size) (fuel : Nat)
    (s : Work src name ty) (hs : WorkValid s) {i : Id} {n : TermNode} (read : src.terms[i]? = some n)
    (room : i < fuel) (d : Id) :
    ∃ v, walk src name ty live fuel s i d = some v ∧ WorkValid (Visit.state v) ∧ Fits src (Work.graph (Visit.state v)) i d (Visit.id v) := by
  induction fuel generalizing i n s d with
  | zero => exact False.elim (Nat.not_lt_zero i room)
  | succ fuel ih =>
    rw [walk]
    split
    · rename_i hit
      exact ⟨_,rfl,hs,hs.hits _ _ _ (Option.some_get hit).symm⟩
    · split
      · rename_i missing
        simp [read] at missing
      · rename_i node actual
        have eq : node = n := Option.some.inj (actual.symm.trans read)
        subst node
        have an := hsrc.rows i n read
        have early := childEarlier older read
        split
        · exact ⟨_,rfl,visitDone hs _ (Fits.self (Work.fromSource s))⟩
        · exact ⟨_,rfl,visitDone hs _ (Fits.self (Work.fromSource s))⟩
        · rename_i other ot key
          obtain ⟨type,existsTy⟩ := oldFree an key
          split
          · rename_i same
            let node : TermNode := ⟨.bound d ty,ty,d+1⟩
            let ann : Annotated (Work.graph s) node := .bound d ty (lt_of_lt_of_le live (Work.fromSource s).types_size_le)
            let ext := putNode_extends (Work.graph s) node
            have row := written_node hs.graph node ann
            have fit : Fits src (putNode (Work.graph s) node).1 i d (putNode (Work.graph s) node).2 :=
              Fits.of_rows read row (by simp [node,type,same.2]) (Nat.le_max_right ..)
            refine ⟨_,rfl,?_,fit⟩
            apply WorkValid.record
            · exact hs.grow ext _ (hs.graph.putNode node ann)
            · exact atHere (by simp [keyAt?,read,key,same.1,same.2]) (putNode_key (Work.graph s) node)
            · exact fit
          · simp only
            exact ⟨_,rfl,visitDone hs _ (Fits.self (Work.fromSource s))⟩
        · rename_i f a key
          obtain ⟨l,r,rl,rr,arr,need,tyLive⟩ := oldApp an key
          obtain ⟨el,er⟩ := early.1 f a key
          obtain ⟨left,runL,hl,fitL⟩ := ih s hs rl (Nat.lt_of_lt_of_le el (Nat.le_of_lt_succ room)) d
          obtain ⟨right,runR,hr,fitR⟩ := ih (Visit.state left) hl rr (Nat.lt_of_lt_of_le er (Nat.le_of_lt_succ room)) d
          obtain ⟨ln,lnRow,lt,lnNeed⟩ := (fitL.later (Visit.grows right)) l rl
          obtain ⟨rn,rnRow,rt,rnNeed⟩ := fitR r rr
          simp [runL,runR,lnRow,rnRow]
          let node : TermNode := ⟨.app (Visit.id left) (Visit.id right),n.ty,max ln.need rn.need⟩
          let ann : Annotated (Work.graph (Visit.state right)) node := .app _ _ rn.ty n.ty lnRow rnRow
            (by simpa [lt,rt,← (Work.fromSource (Visit.state right)).ops] using (Work.fromSource (Visit.state right)).types arr) rfl
            (lt_of_lt_of_le tyLive (Work.fromSource (Visit.state right)).types_size_le)
          let ext := putNode_extends (Work.graph (Visit.state right)) node
          have fit : Fits src (putNode (Work.graph (Visit.state right)) node).1 i d (putNode (Work.graph (Visit.state right)) node).2 :=
            Fits.of_rows read (written_node hr.graph node ann) rfl (by dsimp [node]; omega)
          refine ⟨?_,fit⟩
          apply WorkValid.record
          · exact hr.grow ext _ (hr.graph.putNode node ann)
          · exact atApp (by simp [keyAt?,read,key]) (putNode_key (Work.graph (Visit.state right)) node)
              (Transformation.later (Visit.ok left) ((Visit.grows right).trans ext)) (Transformation.later (Visit.ok right) ext)
          · exact fit
        · rename_i dm b key
          obtain ⟨b0,br,arr,need⟩ := oldLam an key
          have eb := early.2 dm b key
          obtain ⟨child,run,good,fit0⟩ := ih s hs br (Nat.lt_of_lt_of_le eb (Nat.le_of_lt_succ room)) (d+1)
          obtain ⟨bn,row,tyeq,bNeed⟩ := fit0 _ br
          simp [run,row]
          let node : TermNode := ⟨.lam dm (Visit.id child),n.ty,bn.need-1⟩
          let ann : Annotated (Work.graph (Visit.state child)) node := .lam dm _ _ row
            (by simpa [tyeq,← (Work.fromSource (Visit.state child)).ops] using (Work.fromSource (Visit.state child)).types arr)
          let ext := putNode_extends (Work.graph (Visit.state child)) node
          have fit : Fits src (putNode (Work.graph (Visit.state child)) node).1 i d (putNode (Work.graph (Visit.state child)) node).2 :=
            Fits.of_rows read (written_node good.graph node ann) rfl (by dsimp [node]; omega)
          refine ⟨?_,fit⟩
          apply WorkValid.record
          · exact good.grow ext _ (good.graph.putNode node ann)
          · exact atLam ((Work.fromSource (Visit.state child)).trans ext) (by simp [keyAt?,read,key])
              (putNode_key (Work.graph (Visit.state child)) node) (Transformation.later (Visit.ok child) ext)
          · exact fit

/-- The actual memoized source-index/depth traversal returns from every eligible
entry point. In particular its fuel bound follows from allocated addresses. -/
theorem closeBody_total (h : Healthy g) {n : TermNode} (read : g.terms[i]? = some n)
    (name : Name) (ty : Id) (live : ty < g.types.size) :
    ∃ v, closeBody g name ty i = some v ∧ Healthy v.graph ∧
      ∃ r : TermNode, v.graph.terms[v.root]? = some r ∧ r.ty = n.ty ∧ r.need ≤ max n.need 1 := by
  obtain ⟨visit,ran,valid,fit⟩ := walkTotal g h h.prior name ty live (g.terms.size+1)
    (beginWork g name ty) (beginValid h) read (Nat.lt_succ_of_lt (Array.getElem?_eq_some_iff.mp read).1) 0
  have endpoint := fit _ read
  simp [closeBody,live,ran]
  exact ⟨valid.graph,by simpa using endpoint⟩

/-- Abstraction always allocates a closed function at its exact arrow type.
The attached structural semantics of `abstract_located` applies to this run. -/
theorem abstract_total (h : Healthy g) (src : Closed g body ct) (name : Name) (domain : Id) (live : domain < g.types.size) :
    ∃ out id resultType, «abstract» g name domain body = some (out,id) ∧ Healthy out ∧ Extends g out ∧
      out.types[resultType]? = some (.op out.ops.fnOp [domain,ct]) ∧ Nonempty (Closed out id resultType) := by
  obtain ⟨v,got,hv,b,rb,typed,need⟩ := closeBody_total h src.row name domain live
  let ar := arrow hv domain b.ty
  have bk : b.ty = ct := typed
  have arun := arrow_run hv domain b.ty (lt_of_lt_of_le live v.extendsGraph.types_size_le) (type_live (hv.rows _ _ rb))
  change mkArrow v.graph domain b.ty = some (ar.graph,ar.id) at arun
  have tr : ar.graph.types[ar.id]? = some (.op ar.graph.ops.fnOp [domain,b.ty]) := by
    simpa [← ar.grows.ops] using ar.read
  let w := writeNode ar.healthy ⟨.lam domain v.root,ar.id,b.need-1⟩ (.lam _ _ _ (ar.grows.terms rb) tr)
  have shut : b.need - 1 = 0 := by
    change b.need ≤ 1 at need
    omega
  exact ⟨w.graph,w.id,ar.id,by simp [«abstract»,closedB,src.row,got,lambdaCode,rb,arun,w,writeNode],
    w.healthy,(v.extendsGraph.trans ar.grows).trans w.grows,
    by simpa [← w.grows.ops,bk] using w.grows.types tr,⟨⟨_,by simpa [shut] using w.read⟩⟩⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
