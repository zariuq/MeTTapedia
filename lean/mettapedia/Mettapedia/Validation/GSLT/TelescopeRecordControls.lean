module

public import Mettapedia.Validation.GSLT.TelescopeRecord
public import Mettapedia.Validation.GSLT.AuthoredMotion

/-!
# Conversion and application in a dependent comparison record

The last field of `audit` is checked at `Ticket ((λ k. k) i)`. Its
argument has type `Ticket i`. The conversion goes backwards under the
family, so the record must keep the redex and the proof relating it to
the declared argument. A different index still parses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TelescopeRecord.Controls

open Lean (Json)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)
open FamilyRecord (tag)
open Mettapedia.GSLT.Compilation.Correctness

def source (index : String) : String := r#"Module BetaTelescope {
  Theory Data() {
    Inductives {
      Index parameters () indices () : Type {
        Next (i : Index) : Index;
      }
      Ticket parameters () indices (i : Index) : Type {
        Issue (i : Index) : Ticket i;
      }
    }
    Operations { Select (seed : Index) : Index -> Index; }
    Judgments {
      audit[f : [j : Index] Index, i : Index] -> [p : Ticket (f i)];
      ready[i : Index];
    }
    Inferences {
      Identity[i : Index] |- audit(^k.k, i, "Issue"("# ++ index ++ r#"));
      Apply[i : Index] |- ready(?Select[i,i]);
    }
  }
  theory Data()
}"#

/-- Find a reversed step irrespective of the bracketing of transitivity. -/
def reversed (needle : Json) (back : Bool) (proof : Json) : Bool :=
  match proof with
  | .arr ⟨[.str "symm",p]⟩ => reversed needle (!back) p
  | .arr ⟨[.str "trans",p,q]⟩ => reversed needle back p || reversed needle back q
  | .arr ⟨[.str "single",p]⟩ => back && p == needle
  | _ => false
termination_by sizeOf proof
decreasing_by all_goals simp_all +arith

def atTicket (entry : Json) : Bool :=
  match entry with
  | .arr #[.str "field",_,arg,ty,.arr #[.str "convert",fromTy,.str "Type",_,_,proof]] =>
    let i := tag "slot" [Lean.toJson 0]
    let ticket := tag "const" [.str "Ticket"]
    let rhs := tag "app" [tag "lam" [i],i]
    arg == tag "app" [tag "const" [.str "Issue"],i] &&
      fromTy == tag "app" [ticket,i] && ty == tag "app" [ticket,rhs] &&
      reversed (tag "congAppArg" [ticket,tag "betaPi" [i,i]]) false proof
  | _ => false

def check : Decode Nat := do
  let [raw] ← AuthoredMotion.chart (source "i") | throw "ambiguous telescope chart"
  let c ← issue raw none
  let [first,second] ← rows "BetaTelescope" c | throw "missing telescope occurrence"
  let identity ← Json.parse r#"["BetaTelescope",0,"Identity",[["i","Index"]],
    ["relation","audit",[["arrow","Index","Index"],"Index",
      ["Ticket",["apply",["lam",["bound",0]],["var","i"]]]],
      [["lam",["bound",0]],["var","i"],["op","Issue",["var","i"]]]],[]]"#
  let higher ← Json.parse r#"["BetaTelescope",1,"Apply",[["i","Index"]],
    ["relation","ready",["Index"],[["apply",["op","Select",["var","i"]],["var","i"]]]],[]]"#
  unless (← Json.parse first) == identity do throw "changed dependent field or binder"
  unless (← Json.parse second) == higher do throw "application merged with operation fields"
  let metadata ← Json.parse (← signature "BetaTelescope" c)
  let checks ← (← metadata.getObjVal? "checks").getArr?
  unless (checks.filter atTicket).size == 1 do throw "missing or repeated conversion at Ticket"
  let wrong ← AuthoredMotion.chart (source "\"Next\"(i)")
  if wrong.any (fun p => (issue p none).isOk) then throw "off-index argument"
  return 4

end Mettapedia.Validation.GSLT.TelescopeRecord.Controls
