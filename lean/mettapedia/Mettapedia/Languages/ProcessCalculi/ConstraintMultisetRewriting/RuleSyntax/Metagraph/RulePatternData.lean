module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDataCodec
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RegularParts

/-! # Code for the regular patterns already used in addressed clauses
A wildcard and a literal have distinct constructors. Port letters retain
both the constructor tag and operand index. Symbol capture retains the
three regular expressions delimiting a captured span. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleData
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Computability.RegularLanguages (Regex)

def writeRegex (c : Codec A) : Regex A → Tree
  | .zero => .node [] []
  | .epsilon => .node [true] []
  | .char .any => .node [false] []
  | .char (.literal a) => .node [false] [c.write a]
  | .plus x y => .node [] [writeRegex c x,writeRegex c y]
  | .comp x y => .node [true] [writeRegex c x,writeRegex c y]
  | .star x => .node [] [writeRegex c x]

def readRegex (c : Codec A) : Tree → Option (Regex A)
  | .node [] [] => some .zero
  | .node [true] [] => some .epsilon
  | .node [false] [] => some (.char .any)
  | .node [false] [a] => (c.read a).map (fun v => .char (.literal v))
  | .node [] [x,y] => do let l ← readRegex c x; let r ← readRegex c y; return .plus l r
  | .node [true] [x,y] => do let l ← readRegex c x; let r ← readRegex c y; return .comp l r
  | .node [] [x] => (readRegex c x).map .star
  | _ => none

theorem read_written_regex (c : Codec A) (r : Regex A) : readRegex c (writeRegex c r) = some r := by
  induction r with
  | char a => cases a <;> simp [writeRegex,readRegex,c.read_write]
  | _ => simp_all [writeRegex,readRegex]

theorem written_read_regex (c : Codec A) (t : Tree) : ∀ {r}, readRegex c t = some r → writeRegex c r = t := by
  fun_induction readRegex c t with
  | case1 | case2 | case3 => intro r h; simp only [Option.some.injEq] at h; subst r; rfl
  | case4 x =>
    intro r h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [writeRegex,c.write_read hv]
  | case5 x y ihx ihy | case6 x y ihx ihy =>
    intro r h
    obtain ⟨l,hl,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,e⟩ := Option.bind_eq_some_iff.mp rest
    cases e
    simp only [writeRegex,ihx hl,ihy hv]
  | case7 x ih =>
    intro r h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [writeRegex,ih hv]
  | case8 => intro r h; simp_all

def regex (c : Codec A) : Codec (Regex A) :=
  ⟨writeRegex c,readRegex c,read_written_regex c,fun h => written_read_regex c _ h⟩

def letter : Codec RegularParts.Letter := pair bits natural
def group : Codec RegularParts.Group :=
  (record [] (field (regex character) (field (regex character) (field (regex character) done_)))).via
    ⟨fun g => (g.before,g.group,g.after,()),fun (l,m,r,_) => ⟨l,m,r⟩,
      by rintro ⟨_,_,_⟩; rfl,by rintro ⟨_,_,_,⟨⟩⟩; rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleData
