"""Compile a first-order signature with indexed sorts and defining equations to Transform."""
import re

from judgment_check import variables, replace
from lesson import HERE, native, source_forms
from sources import COURSE, LEAN_ROOT, run


def numerals(t):
    if isinstance(t, tuple):
        return tuple(map(numerals, t))
    if t.isdecimal():
        out = "zero"
        for _ in range(int(t)):
            out = ("s",out)
        return out
    return t


def compile_signature(declarations):
    program = []
    def rule(name, inputs, outputs):
        program.append(("rule", name, ("read", *inputs), ("make", *outputs)))
    def app(h, terms):
        return (h, *terms) if terms else h
    for declaration in declarations:
        kind, name, *body = numerals(declaration)
        if kind == "equation":
            lhs, rhs = body
            params = {v: "$field" + str(i) for i, v in enumerate(sorted(variables(lhs)))}
            if variables(rhs) - params.keys():
                raise ValueError(f"{name}: equation has an unbound variable")
            left, right = replace(lhs,params), replace(rhs,params)
            rule("reduce-"+name, [("call-data",left,"$sort")], [("need-data",right)])
            rule("return-"+name, [("call-data",left,"$sort"),("data",right,"$sort","$v")],
                 [("reduct",left,"$sort","$v")])
            continue
        if kind not in ("constructor","function"):
            raise ValueError(f"unknown declaration {kind}")
        fields, result = body
        vals = tuple(f"$v{i}" for i in range(len(fields)))
        args = tuple(f"$a{i}" for i in range(len(fields)))
        env = {v: "$index" + str(i) for i,v in enumerate(sorted(variables((fields,result))))}
        env.update((v,a) for (v,_),a in zip(fields,vals))
        term, value = app(name,args), app(name,vals)
        sort = replace(result,env)
        if args:
            rule("inspect-"+name,[("need-data",term)], [("need-data",a) for a in args])
        checks = [("need-data",term),
                  *(("data",a,replace(t,env),v) for (_,t),a,v in zip(fields,args,vals))]
        if kind == "constructor":
            rule("form-"+name,checks,[("data",term,sort,value)])
        else:
            rule("call-"+name,checks,[("call-data",value,sort)])
            rule("read-"+name,[*checks,("reduct",value,sort,"$v")],[("data",term,sort,"$v")])
            # An open, well-typed application can itself be the common reduct.
            # Nullary definitions must produce a checked body before use.
            if args:
                rule("neutral-"+name,checks,[("data",term,sort,value)])
    rule("read-equality",[("data-claim","$n","$a","$b")],[("need-data","$a"),("need-data","$b")])
    rule("common-reduct",[("data-claim","$n","$a","$b"),("data","$a","$t","$v"),("data","$b","$t","$v")],
         [("common","$n","$a","$b","$v")])
    return program


def lean(t):
    if isinstance(t,str):
        return {"mz":"MyNat.zero","zero":"(0 : Nat)","vnil":"(Vec.nil : Vec Nat 0)"}.get(t,t)
    head, *args = t
    fn = {"s":"Nat.succ","ms":"MyNat.succ","cons":"MyList.cons","head":"Vec.head",
          "vcons":"Vec.cons","fst":"Sigma.fst","val":"Subtype.val"}.get(head,head)
    return "(" + " ".join([fn,*map(lean,args)]) + ")"


def check(n, work):
    custom = n == "05"
    file = "lean-inductive-types.tcalc" if custom else "lean-dependent-pairs.tcalc"
    src = "05_inductive_types.lean" if custom else "06_sigma_dependent.lean"
    original = (COURSE/"Lean"/src).read_text()
    source = original
    exercises = source_forms(HERE/"chapters"/file)
    signatures = source_forms(HERE/"chapters/lean-data-signature.tcalc")
    compiled = compile_signature(signatures)
    blocks = list(re.finditer(r"^theorem (\w+)(.*?) :=.*?(?=\n\s*\n|\nend |\Z)", source, re.M | re.S))
    if [m[1] for m in blocks] != [ex[-1][1] for ex in exercises]:
        raise ValueError(f"{src}: source/native theorem list differs")
    receipts = []
    for ex, block in zip(exercises,blocks):
        _,*givens,claim = ex
        _,name,(_,left,right),how = numerals(claim)
        if how != "refl":
            raise ValueError("the definitional-equality exercise expects refl")
        local = [("data",k,t,k) for _,k,t in givens]
        def common(l,r,program=compiled):
            fs,_=native([*program,*local,("data-claim",name,l,r)],work)
            return [x[4] for x in fs if x[:4] == ("common",name,l,r)]
        values = common(left,right)
        if not values:
            raise ValueError(f"{name}: no common typed reduct")
        if common(left,("ms",right) if name=="myAdd_zero" else ("s",right)):
            raise ValueError(f"{name}: unequal endpoint accepted")
        # Prefer the reduced constructor result when several common terms exist.
        w=min(values,key=lambda x:len(str(x)))
        params = " ".join(f"({k} : " + {"Element":"α","MyList":"MyList α","MyNat":"MyNat"}[typ] + ")"
                          for _,k,typ in givens)
        args = " ".join(k for _,k,_ in givens)
        if any(typ == "Element" for _,_,typ in givens):
            params="{α : Type} "+params
        receipts.append(f"theorem native_{name} {params} : {lean(left)} = {lean(right)} :=\n"
                        f"  calc {lean(left)} = {lean(w)} := rfl\n       _ = {lean(right)} := rfl\n"
                        f"theorem {name}{block[2]} := native_{name} {args}\n#print axioms {name}")
    if not custom:
        for i,bad in enumerate([("head","vnil"),("val",("pack",numerals("4"),("eq-refl",numerals("3"))))]):
            fs,_=native([*compiled,("data-claim","bad",bad,bad)],work)
            if any(f[:2]==("common","bad") for f in fs):
                raise ValueError("malformed indexed argument had a typed reduct")
    for block,ret in reversed(list(zip(blocks,receipts))):
        source=source[:block.start()]+ret+source[block.end():]
    out=work/"DataChapter.lean"
    out.write_text(source)
    checked=run(["lean",out],LEAN_ROOT)
    namespace, = re.findall(r"^namespace (\w+)",original,re.M)
    pinned = work / "OriginalData.lean"
    pinned.write_text(original + "\n" + "\n".join(f"#print axioms {namespace}.{m[1]}" for m in blocks))
    oracle = run(["lean",pinned],LEAN_ROOT)
    audit = lambda text: [x for x in text.splitlines() if x.startswith("'" + namespace + ".") and "axioms" in x]
    if len(audit(checked)) != len(exercises) or audit(checked) != audit(oracle):
        raise ValueError("the readback changed the original Lean axiom dependencies")
    return [m[1] for m in blocks]
