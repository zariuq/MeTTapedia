from chapter_inputs import authored
from lesson import HERE, source_forms, native
from sources import COURSE
from rocq_chapter import Chapter
from portable_terms import Dialect, arrow


def dialect(path):
    sorts = dict(
        N="nat",
        Bit="bool",
        prop="Prop",
        Tm="term",
        Form="form",
        Sub="(nat -> term)",
        Val="(nat -> bool)",
        Ctx="(list form)",
        Ns="(list nat)",
        Vals="(list (nat -> bool))",
        Ty="ty",
        CtxT="context",
        Opt="(option ty)",
        State="state",
        AExp="aexp",
        BExp="bexp",
        Cmd="com",
        Type="Type",
    )
    sig = {}
    words = {}

    def op(k, word, *types):
        sig[k] = arrow(types[:-1], types[-1])
        words[k] = word

    op("zero", "0", "N")
    op("one", "1", "N")
    op("true", "true", "Bit")
    op("false", "false", "Bit")
    for k, target, types in [
        ("nat-eq", "Nat.eqb", ("N", "N", "Bit")),
        ("orb", "orb", ("Bit", "Bit", "Bit")),
        ("andb", "andb", ("Bit", "Bit", "Bit")),
        ("implb", "implb", ("Bit", "Bit", "Bit")),
        ("term-eq", "(@eq term)", ("Tm", "Tm", "prop")),
        ("bit-eq", "(@eq bool)", ("Bit", "Bit", "prop")),
        (
            "choose-term",
            "(fun b:bool => fun x y:term => if b then x else y)",
            ("Bit", "Tm", "Tm", "Tm"),
        ),
    ]:
        op(k, target, *types)
    # Function aliases are transparent to the object checker.
    sorts["Sub"] = "(nat -> term)"
    for k, target, ts in [
        ("member", "(@In form)", ("Form", "Ctx", "prop")),
        ("cons-n", "(@cons nat)", ("N", "Ns", "Ns")),
        ("nil-n", "(@nil nat)", ("Ns",)),
        ("append-n", "(@app nat)", ("Ns", "Ns", "Ns")),
        ("cons-v", "(@cons (nat->bool))", ("Val", "Vals", "Vals")),
        ("nil-v", "(@nil (nat->bool))", ("Vals",)),
        ("append-v", "(@app (nat->bool))", ("Vals", "Vals", "Vals")),
        (
            "map-v",
            "(@map (nat->bool) (nat->bool))",
            (("to", "Val", "Val"), "Vals", "Vals"),
        ),
        ("every-v", "(@forallb (nat->bool))", (("to", "Val", "Bit"), "Vals", "Bit")),
        (
            "choose-form",
            "(fun b:bool => fun x y:form => if b then x else y)",
            ("Bit", "Form", "Form", "Form"),
        ),
        (
            "choose-bit",
            "(fun b:bool => fun x y:bool => if b then x else y)",
            ("Bit", "Bit", "Bit", "Bit"),
        ),
    ]:
        op(k, target, *ts)
    short = path.name.startswith(("ICL14", "ICL15"))
    cs = [("Var" if short else "FVar", ("N",)), ("Bot", ()), ("Imp", ("Form", "Form"))]
    if not short:
        cs += [("And", ("Form", "Form")), ("Or", ("Form", "Form"))]
    d = Dialect(
        sorts,
        sig,
        {"Tm": [("Var", ("N",)), ("Const", ("N",)), ("Node", ("Tm", "Tm"))]},
        words,
    )
    if not path.name.startswith("ICL09"):
        d.constructors = {"Form": cs, "Ns": [("nil-n", ()), ("cons-n", ("N", "Ns"))]}
    d.words.update({("pattern", "nil-n"): "nil", ("pattern", "cons-n"): "cons"})
    d.symbols = {
        k: expand(v, {"Sub": ("to", "N", "Tm"), "Val": ("to", "N", "Bit")})
        for k, v in d.symbols.items()
    }
    return d


def expand(t, aliases):
    return (
        tuple(expand(x, aliases) for x in t)
        if isinstance(t, tuple)
        else aliases.get(t, t)
    )


def definitions(ch, forms, d, work):
    aliases = {"Sub": ("to", "N", "Tm"), "Val": ("to", "N", "Bit")}
    for f in forms:
        tag, name, *args = f
        if tag == "alias":
            ty = expand(args[0], aliases)
            fs, _ = native(
                [*d.facts(), ("sort-request", ty)], work, [HERE / "object-types.tcalc"]
            )
            if ("formed-sort", ty) not in fs:
                raise ValueError(name)
            ch.compare_definition(
                name, f"Definition rebuilt_{name} := {d.sort(ty)}.", "rebuilt_" + name
            )
        elif tag in ("define", "fold"):
            # Expand aliases in sorts while leaving source parameter names intact.
            form = expand(f, aliases)
            recursive, ps, sort, body = d.definition(form, work)
            alias = "rebuilt_" + name
            if recursive:
                body = body.replace("(" + name + " ", "(" + alias + " ")
            code = f"{'Fixpoint' if recursive else 'Definition'} {alias} {ps} : {sort} := {body}."
            ch.compare_definition(name, code, alias)
            d.symbols[name] = arrow([s for _, s in form[2]], form[3])


def check(n, work):
    (path,) = (COURSE / "Coq").glob((f"ICL{n}" if n != "FEAT" else "FEAT01") + "*.v")
    forms = authored(HERE / "chapters/remaining" / ("icl" + n + ".tcalc"))
    ch = Chapter(path.relative_to(COURSE))
    if n == "FEAT":
        from levels_chapter import levels

        levels(ch, work, "rocq")
    d = dialect(path)
    definitions(ch, forms, d, work)
    from later_logic import logic_proof, valuation, existing

    for f in forms:
        if f[0] == "logic":
            from logical_chapter import logical_readback

            logical_readback(ch, f, work)
        elif f[0] in ("nd", "seq"):
            logic_proof(ch, f, work)
        elif f[0] in ("validity", "incompatible"):
            valuation(ch, f, work)
        elif f[0] == "decision":
            valuation(ch, ("decision", f[1], (), *f[2:]), work)
        elif f[0] == "replay":
            existing(ch, f[2], work)
    if any(f[0] == "lf-proof" for f in forms):
        from lf_source import Module, add_proofs

        m = Module()
        for lib in (
            ["base-signature", "feature-rocq"]
            if n == "FEAT"
            else ["unification-signature" if n == "09" else "metalogic-signature"]
        ):
            m.setup(source_forms(HERE / "chapters/remaining" / (lib + ".tcalc")))
        if n == "09":
            ch.helpers += """Lemma native_if_miss (b:bool) (x y:term) : b=false -> (if b then x else y)=y.
Proof. intros ->; reflexivity. Qed.
Lemma native_or_left a b : orb a b=false -> a=false. Proof. destruct a,b; simpl; congruence. Qed.
Lemma native_or_right a b : orb a b=false -> b=false. Proof. destruct a,b; simpl; congruence. Qed.
"""
        if n == "14":
            ch.helpers += """Lemma cf_assume0 g a : nd (a::g) a. Proof. apply nd_ax; left; reflexivity. Qed.
Lemma cf_assume1 g a b : nd (a::b::g) b. Proof. apply nd_ax; right; left; reflexivity. Qed.
Lemma cf_insert g a b z : nd (a::g) z -> nd (a::b::g) z. Proof. intro h; eapply nd_mono; [exact h|].
 intros x [E|H]; [left;exact E|right;right;exact H]. Qed.
"""
        if n == "15":
            ch.helpers += "Definition native_agree (l:list nat) (v w:nat->bool) := forall n, In n l -> v n=w n.\n"
        helpers = {
            "signLit_setv_true": """Lemma cf_hit v n b : setv v n b n=b. Proof. unfold setv; rewrite Nat.eqb_refl; reflexivity. Qed.
Lemma cf_miss v n m b : n<>m -> setv v n b m=v m. Proof. intro H; unfold setv; apply Nat.eqb_neq in H; rewrite H; reflexivity. Qed.
Lemma cf_nhead (n m:nat)(l:list nat) : ~In n (m::l) -> n=m -> False. Proof. intros H ->; apply H; left; reflexivity. Qed.
Lemma cf_ntail (n m:nat)(l:list nat) : ~In n (m::l) -> ~In n l. Proof. intros H Hx; apply H; right; exact Hx. Qed.
""",
            "choose-update": """Definition cf_choices k (l:list (nat->bool)) := map (fun v => setv v k true) l ++ map (fun v => setv v k false) l.
Definition cf_meets l v0 v (w:nat->bool) := In w (allAssign l v0) /\\ native_agree l w v.
Definition cf_unpack (P:(nat->bool)->Prop) (Q:Prop) (f:forall w,P w->Q) (h:ex P) := match h with ex_intro _ w p => f w p end.
Definition cf_eqcases n m (Q:Prop) (y:n=m->Q)(no:n<>m->Q) := match Nat.eq_dec n m with left e => y e | right e => no e end.
Lemma cf_hit v n b : setv v n b n=b. Proof. unfold setv; rewrite Nat.eqb_refl; reflexivity. Qed.
Lemma cf_miss v n m b : n<>m -> setv v n b m=v m. Proof. intro H; unfold setv; apply Nat.eqb_neq in H; rewrite H; reflexivity. Qed.
""",
            "remove_atoms": """Lemma cf_nodup_tail (n:nat) l : NoDup(n::l)->NoDup l. Proof. inversion 1; assumption. Qed.
Lemma cf_nodup_fresh (n:nat) l : NoDup(n::l)->~In n l. Proof. inversion 1; assumption. Qed.
Lemma cf_cast_context g d a : g=d -> nd g a -> nd d a. Proof. intros ->; trivial. Qed.
""",
        }
        if n == "14":
            from later_logic import signed_step

            helpers["kalmar"] = signed_step(
                next(f for f in forms if f[0] == "signed"), work
            )
        add_proofs(ch, forms, m, work, helpers)
    if n == "10":
        from judgment_check import Course
        from judgment_readback import Readback

        sig = [
            *source_forms(HERE / "judgments/list-context.tcalc"),
            *source_forms(HERE / "chapters/remaining/full-nd.tcalc"),
        ]
        c = Course(sig)
        c.theorem(source_forms(HERE / "judgments/nd-weakening.tcalc")[0])
        c.theorem(next(f for f in forms if f[0] == "theorem"))
        if set(c.run(work)) != set(c.theorems):
            raise ValueError("unclosed weakening constructor")
        rd = Readback(c, path.name)
        rd.names.update(conj="And", disj="Or", **{"nd-mono": "derived_nd_mono"})
        rd.blocks = rd.blocks[1:]
        for root in c.theorems.values():
            rd.node(root)
        ch.helpers += "\n".join(rd.blocks) + "\n"
        ch.add(
            "nd_mono",
            "forall G a, nd G a -> forall D, incl G D -> nd D a",
            "intros. eapply derived_nd_mono; eassumption.",
        )
    ch.verify(work)
    return ch.names
