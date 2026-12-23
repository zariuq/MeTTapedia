module

public import Mettapedia.Validation.Lean.PeTTa.NodeStore

/-!
# Operation, depth and input in the PeTTa image cache

Simplifications are decided before looking in the cache. A hit must
select exactly one row. On a miss the value written is the value
returned by the recursive rebuild.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)

open Serial (Gives Invokes Computes Finishes FunctionAt)
open SpaceSemantics (Cases matchValue matchBinding)
open Serial (casesOn singletonPattern)

namespace Terms

open Serial (rowsAt selected Columns)

def imageSlot : NamedSpaces.Name := ⟨"&kernel:images",by decide⟩
def seen (f marks : Atom) := form "Seen" [f,marks]
def imageRow (op depth e r : Atom) := form "Image" [op,depth,e,r]

namespace Syntax

def queryTerm := Index.one termSlot (lookup "form" "marks") (seen (.var "form") (.var "marks"))
def modify := form "kernel:change" [.var "op",.var "k",.var "e",.var "form",.var "marks"]
def imagePattern := imageRow (.var "o") (.var "k") (.var "e") (.var "r")
def build := form "kernel:rebuilt" [.var "op",.var "o",.var "k",.var "e",.var "form"]
def recordImage := form "add-atom" [.symbol "&kernel:images",imagePattern]
def missing := form "let*" [.expression [
  .expression [.var "r",build],.expression [.var "______",recordImage]],.var "r"]
def cached := casesOn (Serial.selection imageSlot imagePattern (.var "r")) [
  (singletonPattern (.var "r"),.var "r"),(.expression [],missing)]
def decideChange := casesOn modify [(.symbol "Inside",cached),(.var "r",.var "r")]
def below := form "let" [seen (.var "form") (.var "marks"),queryTerm,decideChange]
def current (op o k e : Atom) : Subst := [("e",e),("k",k),("o",o),("op",op)]
def context (op o k e f m : Atom) : Subst := [("marks",m),("form",f)] ++ current op o k e
def image := form "kernel:below" [.var "op",packed "op",number 0,.var "e"]

end Syntax

structure CacheCode (p : Program) : Prop where
  shape : Traverses p
  table : ReadsTerms p
  numbers : Intern.NumberCode p
  entry : Definition p "kernel:image" [.var "op",.var "e"] Syntax.image
  descend : Definition p "kernel:below" [.var "op",.var "o",.var "k",.var "e"] Syntax.below
  change : FunctionAt p "kernel:change" 5
  seenData : Serial.callable p "Seen" = false

def images (s : State) (op o k e f m : Atom) :=
  selected (Syntax.context op o k e f m) Syntax.imagePattern (.var "r") (rowsAt s imageSlot)

inductive Cached (p : Program) (s : State) (op o k e f m : Atom) : State → Atom → Prop
  | hit {r} : images s op o k e f m = [r] → Cached p s op o k e f m s r
  | put {u t r} :
      images s op o k e f m = [] →
      Invokes p s "kernel:rebuilt" [op,o,k,e,f] u [r] →
      Effects.insert u (.namedSpace imageSlot) (imageRow o k e r) = some t →
      Cached p s op o k e f m t r

inductive Image (p : Program) (s : State) (op o k e f m : Atom) : State → Atom → Prop
  | direct {t r} : Invokes p s "kernel:change" [op,k,e,f,m] t [r] → r ≠ .symbol "Inside" →
      Image p s op o k e f m t r
  | inside {u t r} : Invokes p s "kernel:change" [op,k,e,f,m] u [.symbol "Inside"] →
      Cached p u op o k e f m t r → Image p s op o k e f m t r

variable {p : Program} {s t : State} {op o k e f m a : Atom}

theorem CacheCode.read (code : CacheCode p)
    (act : Gives p s (Syntax.context op o k e f m) Syntax.cached t a) :
    Cached p s op o k e f m t a := by
  obtain ⟨_,_,_,_,read,selected,action⟩ := Gives.casesOn act
  obtain ⟨same,result⟩ := read.identify ((Columns.one "r").query _ _ _ _)
  rw [(List.cons.inj result).1] at selected
  subst_vars
  rcases Serial.select_cons selected with ⟨hit,rfl⟩ | ⟨_,last⟩
  · obtain ⟨_,single,bound⟩ := Serial.singleton_match hit
    obtain ⟨rfl,rfl⟩ := action.lookup (Serial.matched_variable bound)
    exact .hit single
  · obtain ⟨empty,rfl⟩ := Serial.select_single last
    obtain ⟨none,rfl⟩ := Serial.match_empty empty
    obtain ⟨_,_,steps,out⟩ := Gives.bindings action
    obtain ⟨_,env,r,build,matchR,tail⟩ := steps.prefix
    have inv := code.shape.entry.dispatch.with_args rfl rfl (vs := [op,o,k,e,f])
      (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl)
        (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl)
        (.cons (Returns.lookup _ _ rfl) (.nil _)))))) build
    obtain ⟨_,_,_,write,_,done⟩ := tail.prefix
    cases done
    have resultRef := Serial.bound_variable matchR
    have kept := Serial.binding_preserves matchR
    have data : applySubst env Syntax.imagePattern = imageRow o k e r := by
      simp [Syntax.imagePattern,imageRow,form,applySubst,applySubst.applySubstList,
        kept "o" o rfl,kept "k" k rfl,kept "e" e rfl,resultRef]
    obtain ⟨inserted,_⟩ := Gives.insert imageSlot write
    rw [data] at inserted
    obtain ⟨rfl,rfl⟩ := out.lookup (tail.extends_lookup _ _ resultRef)
    exact .put (Atom.expression.inj none) inv inserted

def TermRow.seen (r : TermRow) := Terms.seen r.node r.marks

theorem seen_hits (rows : List TermRow) (op o k e : Atom) :
    selected (Syntax.current op o k e) (Syntax.lookup "form" "marks")
      (seen (.var "form") (.var "marks")) (rows.map TermRow.row) =
      (entries rows e).map TermRow.seen := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    unfold entries selected at *
    simp only [List.map_cons,List.filterMap_cons,ih,List.filter_cons]
    simp [Syntax.current,Syntax.lookup,TermRow.row,seen,form,
      matchValue,matchValue.matchValues,Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,
      Subst.lookup,applySubst,applySubst.applySubstList]
    split <;> simp_all [TermRow.seen,seen,form]

theorem CacheCode.descend_on (code : CacheCode p) (row : RowAt s e f m)
    (call : Invokes p s "kernel:below" [op,o,k,e] t [a]) : Image p s op o k e f m t a := by
  obtain ⟨rows,store,single⟩ := row.found
  have act := code.descend.invoked (b := Syntax.current op o k e) (by with_unfolding_all rfl) call
  obtain ⟨_,_,_,get,pattern,next⟩ := Gives.bind act
  have fields : Columns p (seen (.var "form") (.var "marks")) :=
    .tuple "Seen" ["form","marks"] rfl code.seenData
  have read := fields.query s (Syntax.current op o k e) termSlot (Syntax.lookup "form" "marks")
  rw [store.listed,seen_hits,single] at read
  obtain ⟨rfl,same⟩ := get.identify (code.table.only.unique.dispatch.unary rfl read
    (code.table.only.only _))
  rw [(List.cons.inj same).1] at pattern
  with_unfolding_all change some (Syntax.context op o k e f m) = some _ at pattern
  rw [← Option.some.inj pattern] at next
  obtain ⟨_,_,_,_,modify,selected,action⟩ := Gives.casesOn next
  have inv := code.change.with_args rfl rfl (vs := [op,k,e,f,m])
    (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl)
      (.cons (Returns.lookup _ _ rfl) (.cons (Returns.lookup _ _ rfl)
      (.cons (Returns.lookup _ _ rfl) (.nil _)))))) modify
  rcases Serial.select_cons selected with ⟨hit,rfl⟩ | ⟨skip,last⟩
  · obtain ⟨rfl,rfl⟩ := Serial.match_symbol hit
    exact .inside inv (code.read action)
  · obtain ⟨bound,rfl⟩ := Serial.select_single last
    obtain ⟨rfl,rfl⟩ := action.lookup (Serial.matched_variable bound)
    exact .direct inv (by rintro rfl; simp [matchValue,Mettapedia.Languages.ProcessCalculi.MORK.matchAtom] at skip)

theorem CacheCode.start (code : CacheCode p) {pairs : Intern.Table}
    (memory : Intern.Holds pairs s) (row : RowAt s e f m)
    (call : Invokes p s "kernel:image" [op,e] t [a]) :
    ∃ (q : Intern.Table) (u : State) (id : Atom),
      Intern.Extension pairs s q u ∧ Intern.Encodes q op id ∧ Image p u op id (number 0) e f m t a := by
  have act := code.entry.binary_vars (by decide) call
  have fn := code.descend.dispatch
  obtain ⟨_,_,first,next⟩ := Finishes.arg (fn.enter (es := [.var "op",Syntax.packed "op",number 0,.var "e"])
    rfl act) (fn.eager 0 (by decide))
  obtain ⟨rfl,sameOp⟩ := first.lookup (v := op) rfl
  rw [sameOp] at next
  obtain ⟨_,id,pack,more⟩ := Finishes.arg next (fn.eager 1 (by decide))
  obtain ⟨q,ext,encoded⟩ := code.numbers.encode memory
    (pack.argument code.numbers.dispatch rfl (v := op) rfl)
  obtain ⟨_,_,z,rest⟩ := Finishes.arg more (fn.eager 2 (by decide))
  obtain ⟨_,_,arg,inv⟩ := Finishes.arg rest (fn.eager 3 (by decide))
  obtain ⟨rfl,sameE⟩ := arg.lookup (v := e) rfl
  rw [sameE] at inv
  obtain ⟨rfl,rfl⟩ := z.grounded
  obtain ⟨rows,store,found⟩ := row.found
  have current : RowAt _ e f m := ⟨_,⟨(ext.rows termSlot (by decide)).trans store.listed⟩,found⟩
  exact ⟨q,_,id,ext,encoded,code.descend_on current ⟨_,_,inv⟩⟩

end Terms

end Mettapedia.Validation.Lean.PeTTa
