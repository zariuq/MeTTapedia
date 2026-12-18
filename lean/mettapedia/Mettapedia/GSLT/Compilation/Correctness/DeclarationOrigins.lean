module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationInterpretation

/-!
# The source of a typed inference in a joined theory

A projected rule determines its application and position within
that application. An export can change the sorts but it preserves
that address. Two occurrences sharing a display label keep their
own addresses. The two paths to an inherited occurrence in a
diamond must agree on its entire spelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition

open Mettapedia.GSLT.LanguageDef
open ModuleSource hiding Block Scope Origin Item
open ParametricDecode (Rule)
open ParametricDeclarations (Written Block Batch)
open ParametricAssembly (Link Layer Contribution)
open ParametricJoins (Scope combine issue assign Origin)

abbrev Item := ModuleAlgebra.Entry Origin Origin (Written Rule)

/-- A constructor replacement acts in the scope just before that
declaration. The same written batch can therefore have different actions
in different theory instances. -/
inductive Passage : Block → List Batch → Block → (Written Rule → Written Rule) → Prop where
  | start {b} : Passage b [] b id
  | cons {x y z b bs f g} : Acts x b y f → Passage y bs z g →
      Passage x (b :: bs) z (g ∘ f)

/-- Once a base has been selected, there is no further choice of
operand permutation along that particular route. -/
theorem Acts.unique {a b d e f g} (h : Acts a b d f) (k : Acts a b e g) :
    d = e ∧ f = g := by
  cases h <;> cases k <;> try exact ⟨rfl,rfl⟩
  · grind
  · grind
  · rename_i p hp q hq
    have same := Except.ok.inj (((planned p).mpr hp).symm.trans ((planned q).mpr hq))
    cases same
    exact ⟨rfl,rfl⟩

theorem Passage.unique {base bs result other f g}
    (h : Passage base bs result f) (k : Passage base bs other g) : result = other ∧ f = g := by
  induction h generalizing other g with
  | start => cases k; exact ⟨rfl,rfl⟩
  | cons step _ ih =>
    cases k with
    | cons next rest =>
      obtain ⟨rfl,rfl⟩ := step.unique next
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩

theorem Layers.passage {base result : Block} {bs : List Batch}
    (h : Layers Receives base bs result) : ∃ f, Passage base bs result f := by
  induction h with
  | nil => exact ⟨_,.start⟩
  | cons step _ ih =>
    obtain ⟨_,act⟩ := step
    obtain ⟨_,rest⟩ := ih
    exact ⟨_,.cons act rest⟩

theorem Passage.label {base result : Block} {bs : List Batch} {f}
    (h : Passage base bs result f) (r : Written Rule) : (f r).body.label = r.body.label := by
  induction h generalizing r with
  | start => rfl
  | cons step _ ih =>
    rw [Function.comp_apply,ih]
    cases step <;> rfl

def introduced : Batch → List (Written Rule)
  | .extend b => b.rules
  | .expose _ | .replace _ => []

/-- A declaration in a local group is acted on by exactly the later
exports and replacements of this group. An imported declaration arrives already checked. -/
def within : List Batch → List (Written Rule × List Batch)
  | [] => []
  | b :: bs => (introduced b).map (fun r => (r,bs)) ++ within bs

def origins : Contribution → List (Written Rule × List Batch)
  | .own actions => within actions
  | .closed b => b.rules.map (fun r => (r,[]))

def actions : Contribution → List Batch
  | .own bs => bs
  | .closed _ => []

def Carried (steps : List Batch) (r t : Written Rule) :=
  ∃ base result f, Passage base steps result f ∧ f r = t

def isImport : Contribution → Bool
  | .closed _ => true
  | .own _ => false

def Owns (link : Link) (c : Contribution) (o : Origin) (r : Written Rule) : Prop :=
  o.application = link.id ∧ o.imported = isImport c ∧
    ∃ src rest, (origins c)[o.position]? = some (src,rest) ∧ Carried rest src r

theorem Acts.exact_rules {base result : Block} {b : Batch} {f} (h : Acts base b result f) :
    result.rules = base.rules.map f ++ introduced b := by
  cases h <;> simp [ParametricJoins.append,ParametricJoins.rename,
    ParametricReplacements.Checked.result,introduced]

theorem Passage.exact_rules {base result : Block} {bs : List Batch} {f} (h : Passage base bs result f) :
    ∃ new, result.rules = base.rules.map f ++ new ∧
      List.Forall₂ (fun p t => Carried p.2 p.1 t) (within bs) new := by
  induction h with
  | start => exact ⟨[],by simp,.nil⟩
  | @cons x y z b bs f g step rest ih =>
    obtain ⟨new,order,issued⟩ := ih
    refine ⟨(introduced b).map g ++ new,?_,List.rel_append ?_ issued⟩
    · simp only [order,step.exact_rules,List.map_append,List.map_map,List.append_assoc]
    · rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      exact (List.Forall₂.imp (fun a _ (h : a = _) => h ▸ ⟨_,_,_,rest,rfl⟩)
        (List.forall₂_refl (Rₐ := Eq) (introduced b)))

theorem Passage.at_index {base result : Block} {bs : List Batch} {f}
    (h : Passage base bs result f) {i : Nat} {r : Written Rule} (here : base.rules[i]? = some r) :
    result.rules[i]? = some (f r) := by
  obtain ⟨_,order,_⟩ := h.exact_rules
  have inside := (List.getElem?_eq_some_iff.mp here).choose
  rw [order,List.getElem?_append_left (by simpa using inside),List.getElem?_map,here]
  rfl

theorem shared {l r out : Scope} {a b : Item} (join : ParametricJoins.join l r = .ok out)
    (left : a ∈ l.rules) (right : b ∈ r.rules) (same : a.origin = b.origin) :
    a = b := by
  have valid := ((ParametricJoins.join_iff ..).mp join).1.2.2.2
  exact valid a (by simp [left]) b (by simp [right]) (.inl same)

theorem at_join {l r out : Scope} (join : ParametricJoins.join l r = .ok out)
    (x : Item) : x ∈ out.rules ↔ x ∈ l.rules ∨ x ∈ r.rules := by
  rw [((ParametricJoins.join_iff ..).mp join).2]
  simp [combine]

private theorem at_issue {base : Scope} {b : Block} {c : Contribution} {site : Link}
    {f : Written Rule → Written Rule} {news}
    (old : ∀ r, Carried (actions c) r (f r))
    (ordered : b.rules = base.rules.map (fun x => f x.body) ++ news)
    (issued : List.Forall₂ (fun p t => Carried p.2 p.1 t) (origins c) news)
    {x : Item} (here : x ∈ (issue site.id (isImport c) base b).rules) :
    (∃ y ∈ base.rules, x.origin = y.origin ∧ Carried (actions c) y.body x.body) ∨
      Owns site c x.origin x.body := by
  obtain ⟨i,hi,atSite⟩ := List.getElem_of_mem here
  have loc := (List.getElem?_eq_getElem hi).trans (congrArg some atSite)
  simp only [issue,assign,List.getElem?_mapIdx] at loc
  obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp loc
  have eq : (base.rules.map (fun x => f x.body) ++ news)[i]? = some w := by rw [← ordered,hw]
  by_cases earlier : i < base.rules.length
  · rw [List.getElem?_append_left (by simpa using earlier),List.getElem?_map,
      List.getElem?_eq_getElem earlier] at eq
    exact .inl ⟨base.rules[i],List.getElem_mem _,by simp [earlier],by
      rw [← Option.some.inj eq]; exact old _⟩
  · have past := Nat.le_of_not_gt earlier
    rw [List.getElem?_append_right (by simpa using past),List.length_map] at eq
    obtain ⟨bound,rfl⟩ := List.getElem?_eq_some_iff.mp eq
    have pos := bound.trans_eq issued.length_eq.symm
    right
    simp only [Owns,List.getElem?_eq_none past]
    exact ⟨rfl,rfl,_,_,List.getElem?_eq_getElem pos,(List.forall₂_iff_get.mp issued).2 _ pos bound⟩

theorem Installed.origin {base next : Scope} {c : Contribution} {site : Link}
    (h : Installed site.id base c next) {x : Item} (here : x ∈ next.rules) :
    (∃ y ∈ base.rules, x.origin = y.origin ∧ Carried (actions c) y.body x.body) ∨
      Owns site c x.origin x.body := by
  cases h with
  | closed b =>
    refine at_issue (b := ParametricJoins.append base.spelling b) (f := id) (news := b.rules)
      (fun r => ⟨base.spelling,_,_,.start,rfl⟩) ?_ ?_ here
    · simp [ParametricJoins.append,Scope.spelling]
    · rw [origins,List.forall₂_map_left_iff]
      exact List.Forall₂.imp (fun a _ (h : a = _) => h ▸ ⟨b,_,_,.start,rfl⟩)
        (List.forall₂_refl (Rₐ := Eq) b.rules)
  | @own bs b h _ =>
    obtain ⟨f,pass⟩ := h.passage
    obtain ⟨new,order,issued⟩ := pass.exact_rules
    refine at_issue (c := .own bs) (b := b) (site := site) (f := f) (news := new) (fun r => ⟨_,_,_,pass,rfl⟩) ?_ issued
      ((ParametricJoins.distinct_order _).subset here)
    simpa [Scope.spelling,Function.comp_def] using order

abbrev History := List (Link × Contribution)

/-- A route starts at an actual written occurrence and follows only
the parent edges of the receiving applications. -/
inductive Route (history : History) (o : Origin) : Nat → Written Rule → Prop where
  | original {site b r} : (site,b) ∈ history → Owns site b o r → Route history o site.id r
  | inheritAt {site b i r t} : (site,b) ∈ history → i ∈ site.parents →
      Route history o i r → Carried (actions b) r t → Route history o site.id t

theorem Route.extend {history larger : History} {o i r} (h : Route history o i r)
    (subset : history ⊆ larger) : Route larger o i r := by
  induction h with
  | original mem own => exact .original (subset mem) own
  | inheritAt mem edge _ up ih => exact .inheritAt (subset mem) edge ih up

theorem Route.owner {history : History} {o i r} (h : Route history o i r) :
    ∃ action ∈ history, ∃ source rest, o.application = action.1.id ∧
      o.imported = isImport action.2 ∧
      (origins action.2)[o.position]? = some (source,rest) ∧ source.body.label = r.body.label := by
  induction h with
  | @original site b r mem own =>
    obtain ⟨app,kind,source,rest,atPos,_,_,_,pass,rfl⟩ := own
    exact ⟨(site,b),mem,source,rest,app,kind,atPos,(pass.label source).symm⟩
  | inheritAt _ _ _ up ih =>
    obtain ⟨_,_,_,pass,rfl⟩ := up
    rw [pass.label]
    exact ih

def Records (past : History) (i : Nat) (s : Scope) : Prop :=
  ∀ x ∈ s.rules, Route past x.origin i x.body

private theorem in_scope {seen : List (Nat × Scope)} {i : Nat} {s : Scope}
    (h : seen.lookup i = some s) : (i,s) ∈ seen := by
  obtain ⟨before,after,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem Visible.records {seen : List (Nat × Scope)} {parents : List Nat} {s : Scope}
    (h : Visible seen parents s) (past : History)
    (known : ∀ a ∈ seen, Records past a.1 a.2) :
    ∀ x ∈ s.rules, ∃ i ∈ parents, Route past x.origin i x.body := by
  induction h with
  | empty => intro x hx; cases hx
  | single h => exact fun x hx => ⟨_,List.mem_cons_self,known _ (in_scope h) x hx⟩
  | more hx _ agree ih =>
    intro x h
    rcases (at_join ((ParametricJoins.join_iff ..).mpr ⟨agree,rfl⟩) x).mp h with l | r
    · exact ⟨_,List.mem_cons_self,known _ (in_scope hx) x l⟩
    · obtain ⟨i,inside,route⟩ := ih x r
      exact ⟨i,List.mem_cons_of_mem _ inside,route⟩

theorem Selection.records {checks} {seen : List (Nat × Scope)} {links : List Link}
    {bs : List Contribution} {s : Scope} (h : Selection checks seen links bs s)
    (past : History) (known : ∀ a ∈ seen, Records past a.1 a.2)
    (order : seen.map Prod.fst = past.map (·.1.id)) :
    ∃ id, ((past ++ links.zip bs).map (·.1.id)).getLast? = some id ∧
      Records (past ++ links.zip bs) id s := by
  induction h generalizing past with
  | @selected seen i s atEnd _ =>
    simp only [List.zip_nil_left,List.append_nil]
    exact ⟨i,by rw [← order,List.getLast?_map,atEnd]; rfl,known _ (List.mem_of_getLast? atEnd)⟩
  | @enter seen site links b bs base next s fresh visible installed _ ih =>
    have prev := visible.records past known
    rw [List.zip_cons_cons,← List.singleton_append,← List.append_assoc]
    apply ih
    · intro a ha x hx
      rcases List.mem_append.mp ha with old | new
      · exact (known a old x hx).extend (fun _ m => List.mem_append_left _ m)
      obtain rfl := List.mem_singleton.mp new
      rcases installed.origin hx with inherited | written
      · obtain ⟨y,mem,orig,name⟩ := inherited
        obtain ⟨parent,edge,route⟩ := prev y mem
        rw [orig]
        exact .inheritAt (site := site) (by simp) edge (route.extend (fun _ m => List.mem_append_left _ m)) name
      · exact .original (site := site) (by simp) written
    · simp [order]

private theorem source_of {A : Type} {nodes : List (Link × Layer A)}
    {supply : Layer A → LbnfDecode.Decode Contribution} {bs : List Contribution}
    (used : (nodes.map Prod.snd).mapM supply = .ok bs)
    {action} (member : action ∈ (nodes.map Prod.fst).zip bs) :
    ∃ layer, (action.1,layer) ∈ nodes ∧ supply layer = .ok action.2 := by
  induction nodes generalizing bs with
  | nil => simp at member
  | cons p nodes ih =>
    rw [List.map_cons,List.mapM_cons] at used
    obtain ⟨b,hb,rest⟩ := SortReadback.bind_ok used
    obtain ⟨more,hm,eq⟩ := SortReadback.bind_ok rest
    obtain rfl := Except.ok.inj eq
    rw [List.map_cons,List.zip_cons_cons] at member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨p.2,by simp,hb⟩
    · obtain ⟨l,h,ok⟩ := ih hm tail
      exact ⟨l,List.mem_cons_of_mem _ h,ok⟩

/-- A source application supplies the selected occurrence at its
local ordinal. The actual spelling includes the exports along its
route and the typed bindings at its operational use. -/
structure Address {A : Type}
    (provide : Layer A → LbnfDecode.Decode Contribution)
    (e : ParametricAssembly.Entry A) (i : Nat) (r : Written Rule) where
  layer : Layer A
  site : Link
  selected : (site,layer) ∈ e.nodes
  contribution : Contribution
  provision : provide layer = .ok contribution
  supplies : List Contribution
  all : e.inputs.mapM provide = .ok supplies
  scope : Scope
  joined : ParametricAssembly.assemble e.checks [] e.links supplies = .ok scope
  occurrence : Item
  located : scope.rules[i]? = some occurrence
  root : Nat
  last : ((e.links.zip supplies).map (·.1.id)).getLast? = some root
  route : Route (e.links.zip supplies) occurrence.origin root occurrence.body
  source : Written Rule
  later : List Batch
  application : occurrence.origin.application = site.id
  kind : occurrence.origin.imported = isImport contribution
  introducedAt : (origins contribution)[occurrence.origin.position]? = some (source,later)
  owner : source.body.label = r.body.label
  spelling : (if occurrence.origin.imported then occurrence.body else
      ParametricDeclarations.reading (ParametricDeclarations.fieldCounts scope.spelling) occurrence.body) = r

theorem origin {A : Type} {library : Library}
    {spell : List A → LbnfDecode.Decode (List Batch)} {e : ParametricAssembly.Entry A} {out}
    (read : ParametricAssembly.assembleWith library spell e = .ok out)
    (i : FamilyFormation.Position out.declarations.signature) :
    Nonempty (Address (ParametricAssembly.provide library spell) e i.val
      (SortReadback.quoteScheme ParametricImports.moveRule (out.declarations.signature.rules.get i))) := by
  obtain ⟨_,bs,s,layers,joined,eq⟩ := linked read
  have pos : s.reading.rules[i.val]? =
      some (SortReadback.quoteScheme ParametricImports.moveRule (out.declarations.signature.rules.get i)) := by
    rw [← eq,ParametricJoins.contents,ParametricJoins.block,List.getElem?_map,
      List.getElem?_eq_getElem i.isLt]
    rfl
  simp only [Scope.reading,List.getElem?_map] at pos
  obtain ⟨item,present,written⟩ := Option.map_eq_some_iff.mp pos
  obtain ⟨root,last,known⟩ := ((selection_iff ..).mp joined).records [] (by simp) rfl
  have route := known item (List.mem_of_getElem? present)
  obtain ⟨pair,member,source,later,app,kind,site,name⟩ := route.owner
  obtain ⟨layer,selected,used⟩ := source_of layers member
  refine ⟨⟨layer,pair.1,selected,pair.2,used,bs,layers,s,joined,item,present,
    root,last,route,source,later,app,kind,site,?_,written⟩⟩
  rw [← written]
  cases item.origin.imported <;> exact name

theorem grammar_origin {library : List (String × ParametricAssembly.Dependency)} {tree out}
    (read : ParametricAssembly.read library tree = .ok out) :
    ∃ src e, ParametricAssembly.decompose tree = .ok src ∧ ParametricAssembly.plan src = .ok e ∧
      ∀ i : FamilyFormation.Position out.declarations.signature,
        Nonempty (Address (ParametricAssembly.provide (fun file => (library.lookup file).map Except.ok)
          ParametricAssembly.syntaxBlocks) e i.val
          (SortReadback.quoteScheme ParametricImports.moveRule (out.declarations.signature.rules.get i))) := by
  unfold ParametricAssembly.read at read
  obtain ⟨src,source,read⟩ := SortReadback.bind_ok read
  obtain ⟨e,selected,assembled⟩ := SortReadback.bind_ok read
  exact ⟨src,e,source,selected,origin assembled⟩

theorem command_origin {library : Sources} {e out}
    (read : ParametricDeclarations.read library e = .ok out)
    (i : FamilyFormation.Position out.declarations.signature) :
    Nonempty (Address (supplied library) e i.val
      (SortReadback.quoteScheme ParametricImports.moveRule (out.declarations.signature.rules.get i))) :=
  origin (library := fun file => library.lookup file) (spell := Except.ok) read i

#print axioms Passage.unique
#print axioms Passage.at_index
#print axioms command_origin
#print axioms grammar_origin

#print axioms shared
#print axioms Selection.records

end Mettapedia.GSLT.Compilation.Correctness.DeclarationComposition
