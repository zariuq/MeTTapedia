import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeWorld

/-! Live Dedukti primitive issuance. The caller supplies syntax addresses
and prior typing/convertibility occurrences. Each operation constructs its
conclusion in the same graph. Semantic evidence is erased by compilation. -/
namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
open Mettapedia.GSLT.LanguageDef LF LFTyping
open Mettapedia.GSLT.Dedukti (Theory HasType Conv RootStep Step)

def observed (action : Option α) : Option {x // action = some x} :=
  match action with | none => none | some x => some ⟨x,rfl⟩

theorem observed_success {a : Option α} {x : α} (yes : a = some x) :
    observed a = some ⟨x,yes⟩ := by cases yes; rfl

theorem observed_iff {a : Option α} {x : {v // a = some v}} :
    observed a = some x ↔ a = some x.val := ⟨fun _ => x.property,fun h => observed_success h⟩

theorem made_row {g : Arena} (k : Node) (out : Built g) (f : make g k = some out) :
    out.arena.rows[out.addr]? = some k := by
  by_cases ok : ∀ c ∈ k.children, c < g.rows.size
  · obtain ⟨b,run,row⟩ := make_ok k ok
    cases Option.some.inj (run.symm.trans f)
    exact row
  · simp [make,ok] at f

theorem substituted {b : Built g} (read : Reads g term t) (rep : Reads g arg x)
    (f : substitute g 0 arg term g = some b) : Reads b.arena b.addr (subst0 x t) := by
  obtain ⟨v,ran,valid⟩ := substitute_ok rep read (.refl _) 0
  cases Option.some.inj (ran.symm.trans f)
  exact valid

structure Signed (θ : Theory) (g : Arena) where
  statement : Judgment
  valid : Valid θ g statement

structure Issued (g : Arena) (θ : Theory) where
  arena : Arena
  grows : Extends g arena
  fact : Signed θ arena

def unchanged (g : Arena) (j : Judgment) (v : Valid θ g j) : Issued g θ := ⟨g,.refl _,j,v⟩

private def issueSort (θ : Theory) (g : Arena) (ctx : List Nat) : Option (Issued g θ) := do
  if valid : known g ctx then
    let ⟨a,ma⟩ ← observed (make g (.sort .type))
    let ⟨b,mb⟩ ← observed (make a.arena (.sort .kind))
    let e := a.grows.trans b.grows
    have ra := (Reads.sort (made_row _ _ ma)).later b.grows
    have rb := Reads.sort (made_row _ _ mb)
    return ⟨b.arena,e,.typing ctx a.addr b.addr,⟨⟨((known_iff ..).mp valid).later e,ra.live,rb.live⟩,
      by simp only [Judgment.Holds,ra.den_eq,rb.den_eq]; exact .sort rfl⟩⟩
  else none

private def issueVar (θ : Theory) (g : Arena) (ctx : List Nat) (k : Nat) : Option (Issued g θ) := do
  if ok : known g ctx then
    let cx := (known_iff ..).mp ok
    let ⟨j,atJ⟩ ← observed ctx[k]?
    let ⟨a,got⟩ ← observed (lookup g ctx k)
    let ⟨b,made⟩ ← observed (make a.arena (.var k))
    have rd : Reads a.arena a.addr (lift (k+1) 0 (den g j)) := by
      obtain ⟨u,run,good⟩ := lookup_ok cx atJ
      cases Option.some.inj (got.symm.trans run); exact good
    have rt := rd.later b.grows
    have v := Reads.var (made_row _ _ made)
    let grow := a.grows.trans b.grows
    return ⟨b.arena,grow,.typing ctx b.addr a.addr,⟨⟨cx.later grow,v.live,rt.live⟩,by
      simp only [Judgment.Holds,v.den_eq,rt.den_eq,cx.den_eq grow]
      exact .var (by simp [source_lookup,atJ])⟩⟩
  else none

private def issueConst (g : Arena) (w : World) (cert : w.Live g) (ctx : List Nat) (n : String) :
    Option (Issued g (w.source g)) := do
  if ok : known g ctx then
    let ⟨entry,atE⟩ ← observed (w.find n)
    let ⟨v,mk⟩ ← observed (make g (.con n))
    have term := Reads.con (made_row _ _ mk)
    have ty := (cert.decl entry (find_mem w n atE)).1
    return ⟨v.arena,v.grows,.typing ctx v.addr entry.type,⟨⟨((known_iff ..).mp ok).later v.grows,term.live,v.grows.live ty⟩,by
      simp only [Judgment.Holds,term.den_eq,v.grows.den_eq ty]
      exact .con (by simp [World.source,atE])⟩⟩
  else none

private def formPi (g : Arena) (θ : Theory) {ctx dom sort declared cod sc}
    (domOK : Valid θ g (.typing ctx dom sort)) (bodyOK : Valid θ g (.typing declared cod sc)) :
    Option (Issued g θ) := do
  if localCtx : declared = dom :: ctx then
    let ⟨s,atS⟩ ← observed (sortAt g sort)
    let ⟨t,atT⟩ ← observed (sortAt g sc)
    if domain : s = .type then
      let ⟨node,made⟩ ← observed (make g (.bin .pi dom cod))
      let a := den_reads g dom domOK.live.2.1
      let b := den_reads g cod bodyOK.live.2.1
      have formed := Reads.bin (made_row _ _ made) (a.later node.grows) (b.later node.grows)
      have sortD := ((sortAt_iff ..).mp atS).den_eq
      have sortC := ((sortAt_iff ..).mp atT).den_eq
      return ⟨node.arena,node.grows,.typing ctx node.addr sc,⟨⟨domOK.live.1.later node.grows,node.live,node.grows.live bodyOK.live.2.2⟩,by
        have d := domOK.holds
        have c := bodyOK.holds
        simp only [Judgment.Holds,sortD,domain] at d
        simp only [Judgment.Holds,sortC,localCtx,List.map_cons] at c
        simp only [Judgment.Holds,formed.den_eq,domOK.live.1.den_eq node.grows,node.grows.den_eq bodyOK.live.2.2,sortC]
        exact .pi d c (by cases t <;> decide +kernel)⟩⟩
    else none
  else none

private def formLam (g : Arena) (θ : Theory) {ctx dom sort localCtx body ty sortCtx formedTy codSort}
    (domOK : Valid θ g (.typing ctx dom sort)) (bodyOK : Valid θ g (.typing localCtx body ty))
    (formation : Valid θ g (.typing sortCtx formedTy codSort)) : Option (Issued g θ) := do
  if scope : localCtx = dom :: ctx ∧ sortCtx = dom :: ctx ∧ formedTy = ty then
    let ⟨ds,atD⟩ ← observed (sortAt g sort)
    let ⟨bs,atB⟩ ← observed (sortAt g codSort)
    if proper : ds = .type then
      let ⟨term,newTerm⟩ ← observed (make g (.bin .lam dom body))
      let ⟨pi,newPi⟩ ← observed (make term.arena (.bin .pi dom ty))
      let growth := term.grows.trans pi.grows
      have l := den_reads g dom domOK.live.2.1
      have bodyRead := den_reads g body bodyOK.live.2.1
      have bodyTy := den_reads g ty bodyOK.live.2.2
      have val := (Reads.bin (made_row _ _ newTerm) (l.later term.grows) (bodyRead.later term.grows)).later pi.grows
      have tp := Reads.bin (made_row _ _ newPi) (l.later growth) (bodyTy.later growth)
      return ⟨pi.arena,growth,.typing ctx term.addr pi.addr,⟨⟨domOK.live.1.later growth,val.live,tp.live⟩,by
        have d := domOK.holds
        have c := formation.holds
        have b := bodyOK.holds
        simp only [Judgment.Holds,((sortAt_iff ..).mp atD).den_eq,proper] at d
        simp only [Judgment.Holds,((sortAt_iff ..).mp atB).den_eq,scope.2.1,scope.2.2,List.map_cons] at c
        simp only [Judgment.Holds,scope.1,List.map_cons] at b
        simp only [Judgment.Holds,val.den_eq,tp.den_eq,domOK.live.1.den_eq growth]
        exact .lam (resultSort := bs) d c (by cases bs <;> decide +kernel) b⟩⟩
    else none
  else none

private def formApp (g : Arena) (θ : Theory) {ctx f ty ctx' x a}
    (fn : Valid θ g (.typing ctx f ty)) (arg : Valid θ g (.typing ctx' x a)) : Option (Issued g θ) := do
  let ⟨row,r⟩ ← observed g.rows[ty]?
  match shape : row with
  | .bin .pi dom body =>
    have piRow := r.trans (congrArg some shape)
    if agree : ctx' = ctx ∧ dom = a then
      let ⟨result,sub⟩ ← observed (substitute g 0 x body g)
      let ⟨term,made⟩ ← observed (make result.arena (.bin .app f x))
      let e := result.grows.trans term.grows
      have fRead := den_reads g f fn.live.2.1
      have xRead := den_reads g x arg.live.2.1
      have bLive := lt_trans (g.earlier ty _ piRow body (by simp [Node.children])) fn.live.2.2
      have aRead := Reads.bin (made_row _ _ made) (fRead.later e) (xRead.later e)
      have substRead := (substituted (den_reads g body bLive) xRead sub).later term.grows
      return ⟨term.arena,e,.typing ctx term.addr result.addr,⟨⟨fn.live.1.later e,aRead.live,substRead.live⟩,by
        have ft := fn.holds
        have xt := arg.holds
        simp only [Judgment.Holds,(binRead g piRow).den_eq,Head.join] at ft
        simp only [Judgment.Holds,agree.1,← agree.2] at xt
        simp only [Judgment.Holds,aRead.den_eq,substRead.den_eq,fn.live.1.den_eq e,Head.join]
        exact .app ft xt⟩⟩
    else none
  | _ => none

private def convert (g : Arena) (θ : Theory) {ctx t old a b ctx' target sort}
    (source : Valid θ g (.typing ctx t old)) (eq : Valid θ g (.equal a b))
    (toType : Valid θ g (.typing ctx' target sort)) : Option (Issued g θ) := do
  let ⟨s,atS⟩ ← observed (sortAt g sort)
  if same : old = a ∧ b = target ∧ ctx' = ctx then
    return unchanged g (.typing ctx t target) ⟨⟨source.live.1,source.live.2.1,toType.live.2.1⟩,by
      have origin := source.holds
      have dest := toType.holds
      have path := eq.holds
      simp only [Judgment.Holds,same.1] at origin
      simp only [Judgment.Holds,same.2.1] at path
      simp only [Judgment.Holds,((sortAt_iff ..).mp atS).den_eq,same.2.2] at dest
      exact .conv origin path dest⟩
  else none

inductive TypingOp where
  | sort (ctx : List Nat)
  | var (ctx : List Nat) (index : Nat)
  | const (ctx : List Nat) (name : String)
  | product | abs | apply | conv
  deriving Repr, DecidableEq

def typing (w : World) (g : Arena) (active : w.Live g) (op : TypingOp) (ps : List (Signed (w.source g) g)) :
    Option (Issued g (w.source g)) :=
  match op,ps with
  | .sort ctx,[] => issueSort _ g ctx
  | .var ctx i,[] => issueVar _ g ctx i
  | .const ctx n,[] => issueConst g w active ctx n
  | .product,[⟨.typing _ _ _,d⟩,⟨.typing _ _ _,c⟩] => formPi g _ d c
  | .abs,[⟨.typing _ _ _,d⟩,⟨.typing _ _ _,b⟩,⟨.typing _ _ _,f⟩] => formLam g _ d b f
  | .apply,[⟨.typing _ _ _,f⟩,⟨.typing _ _ _,a⟩] => formApp g _ f a
  | .conv,[⟨.typing _ _ _,v⟩,⟨.equal _ _,e⟩,⟨.typing _ _ _,t⟩] => convert g _ v e t
  | _,_ => none

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
