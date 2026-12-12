module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiNativeSession

/-! Inspect a rewrite schema once per addressed row. A compact variable set
preserves the occurrence and linearity tests even when the displayed pattern
has exponentially many repeated subterms. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
open Mettapedia.GSLT.LanguageDef LF LFTyping
open Mettapedia.GSLT.Dedukti (algebraic patternVars headConst)

structure Info where
  head : Option String
  algebraic : Bool
  vars : Finset Nat
  linear : Bool
  need : Nat
  deriving DecidableEq, Inhabited

def infoSort : Info := ⟨none,true,∅,true,0⟩
def infoCon (c : String) : Info := ⟨some c,true,∅,true,0⟩
def infoVar (k : Nat) : Info := ⟨none,true,{k},true,k+1⟩

def joinInfo : Head → Info → Info → Info
  | .app,f,x => ⟨f.head,f.head.isSome && f.algebraic && x.algebraic,f.vars ∪ x.vars,
      f.linear && x.linear && decide (Disjoint f.vars x.vars),max f.need x.need⟩
  | .pi,a,b | .lam,a,b => ⟨none,false,∅,true,max a.need (b.need-1)⟩

def termInfo : Term → Info
  | .srt _ => infoSort
  | .con c => infoCon c
  | .var n => infoVar n
  | .lam a b => joinInfo .lam (termInfo a) (termInfo b)
  | .pi a b => joinInfo .pi (termInfo a) (termInfo b)
  | .app a b => joinInfo .app (termInfo a) (termInfo b)

private theorem termInfo_bin (h : Head) (a b : Term) :
    termInfo (h.join a b) = joinInfo h (termInfo a) (termInfo b) := by cases h <;> rfl

theorem termInfo_head (t : Term) : (termInfo t).head = headConst t := by
  induction t <;> simp_all [termInfo,joinInfo,headConst,infoSort,infoCon,infoVar]

theorem termInfo_algebraic (t : Term) :
    (termInfo t).algebraic = algebraic false t ∧
    ((termInfo t).head.isSome && (termInfo t).algebraic) = algebraic true t := by
  induction t with
  | app f x lf rx =>
    simp only [termInfo,joinInfo,algebraic,←lf.2,←rx.1,Bool.and_assoc]
    cases (termInfo f).head <;> simp
  | _ => simp [termInfo,joinInfo,algebraic,infoSort,infoVar,infoCon]

theorem termInfo_vars (t : Term) : (termInfo t).vars = (patternVars t).toFinset := by
  induction t <;> simp_all [termInfo,joinInfo,patternVars,infoSort,infoVar,infoCon,List.toFinset_append]

theorem termInfo_linear (t : Term) : (termInfo t).linear = decide (patternVars t).Nodup := by
  induction t with
  | app f x lf lx =>
    apply Bool.eq_iff_iff.mpr
    simp [termInfo,joinInfo,patternVars,lf,lx,termInfo_vars,List.nodup_append,Finset.disjoint_left]
    grind
  | _ => simp [termInfo,joinInfo,patternVars,infoSort,infoCon,infoVar]

theorem termInfo_scope (t : Term) (k : Nat) : (termInfo t).need ≤ k ↔ WellScoped k t := by
  induction t generalizing k with
  | var i =>
    simp only [termInfo,infoVar]
    exact ⟨fun h => .var (by omega),fun h => by cases h; omega⟩
  | con _ => exact ⟨fun _ => .con, fun _ => Nat.zero_le _⟩
  | srt _ => exact ⟨fun _ => .srt, fun _ => Nat.zero_le _⟩
  | app a b l r | lam a b l r | pi a b l r =>
    simp only [termInfo,joinInfo,sup_le_iff]
    constructor
    · rintro ⟨p,q⟩
      first | exact .app ((l _).mp p) ((r _).mp q)
            | exact .pi ((l _).mp p) ((r _).mp (by omega))
            | exact .lam ((l _).mp p) ((r _).mp (by omega))
    · intro formed
      cases formed; rename_i left right
      exact ⟨(l _).mpr left,by have := (r _).mpr right; omega⟩

def infoRow (a : Array Info) : Node → Info
  | .sort _ => infoSort
  | .con c => infoCon c
  | .var k => infoVar k
  | .bin h l r => joinInfo h (a[l]?.getD default) (a[r]?.getD default)

def scan (g : Arena) : Nat → Array Info
  | 0 => #[]
  | n+1 =>
    let a := scan g n
    match g.rows[n]? with
    | none => a
    | some row => a.push (infoRow a row)

def inspect (g : Arena) (i : Nat) := (scan g (i+1))[i]?

private theorem scan_correct (g : Arena) (n : Nat) (bound : n ≤ g.rows.size) :
    (scan g n).size = n ∧ ∀ i < n, (scan g n)[i]? = some (termInfo (den g i)) := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    obtain ⟨size,prev⟩ := ih (by omega)
    have live : n < g.rows.size := by omega
    let row := g.rows[n]
    have rd : g.rows[n]? = some row := Array.getElem?_eq_getElem live
    have rowMeaning : infoRow (scan g n) row = termInfo (den g n) := by
      cases key : row with
      | sort s => rw [(Reads.sort (rd.trans (congrArg some key))).den_eq]; rfl
      | var i => rw [(Reads.var (rd.trans (congrArg some key))).den_eq]; rfl
      | con c => rw [(Reads.con (rd.trans (congrArg some key))).den_eq]; rfl
      | bin h l r =>
        have atNode := rd.trans (congrArg some key)
        have ll := g.earlier _ _ atNode l (by simp [Node.children])
        have rr := g.earlier _ _ atNode r (by simp [Node.children])
        simp [infoRow,(binRead g atNode).den_eq,termInfo_bin,prev _ ll,prev _ rr]
    simp only [scan,rd,Array.size_push,size]
    refine ⟨trivial,?_⟩
    intro i hi
    by_cases last : i = n
    · subst i
      have appended := Array.getElem?_push_size (xs := scan g n) (x := infoRow (scan g n) row)
      rw [size] at appended
      exact appended.trans (congrArg some rowMeaning)
    · simpa [Array.getElem?_push,size,last] using prev i (by omega)

theorem inspect_live (g : Arena) (live : i < g.rows.size) : inspect g i = some (termInfo (den g i)) :=
  (scan_correct g (i+1) (by omega)).2 i (by omega)

end Mettapedia.Logic.TierZero.Adequacy.DeduktiNative
