"""Negative examples inside otherwise usable theories.

Only a declaration refusal is a negative observation. Failure to read
the file, an unresolved import or a skipped selector cannot discharge it.
The existing scenario files supply the explanations for the layer,
negative-premise and name-inference examples.
"""
from functools import lru_cache
import re

NO_SOURCE = "the sorts in this rewrite do not fit, or a name in it has none"
EQUATION_SORT = "the sorts in this equation do not fit, or a name in it has none"


@lru_cache(maxsize=None)
def controls(directory):
    expected = {}

    def add(stem, names, why):
        for name in names.split():
            key = "fixtures/" + stem + ".module", name
            if key in expected:
                raise ValueError(f"duplicate negative example {key}")
            expected[key] = why

    for stem in ("purse_layers", "absent_judgments", "undeclared_names"):
        seen = set()
        for row in (directory / (stem + ".expected")).read_text().splitlines():
            match = re.match(r'^\(refused "([^"]+)" "([^"]+)" ', row)
            if match:
                name, reason = match.groups()
                written = name in {"OutputInWords", "PlaceWithoutNot", "TwoReadings"} or name in seen
                add(stem + ("_in_words" if written else ""), name, reason)
                seen.add(name)

    for role, why in [
        ("Fresh", "a fresh variable has an undeclared sort"),
        ("Unknown", "an inference has a name of an undeclared sort"),
        ("Claim", "a claim has an undeclared sort"),
        ("Port", "a judgment uses an undeclared sort"),
        ("Field", "undeclared constructor argument sort"),
        ("Law", "undeclared context sort"), ("Step", "undeclared context sort"),
    ]:
        for typ in ("Nut", "Fin") if role == "Claim" else ("Nut", "Fin", "Arrow"):
            add("undeclared_sorts", role + typ, why)
            add("undeclared_sorts", role + typ + "More", "unknown sort in a scheme")
    add("undeclared_sorts", "ClaimOne UnknownOne", "wrong number of sort arguments")
    add("undeclared_sorts", "MixedMore", "incompatible sorts")
    add("undeclared_sorts", "Mixed", EQUATION_SORT)
    add("hidden_moves", "Steps StepsMore Classes", "a computed judgment is defined by its declared computation")
    add("judgments_with_proofs", "Misplaced", "a judgment argument has the wrong sort")
    shadow = "a variable of a premise stands below two binders of the same name"
    capture = "a rewrite needs a declared capture at every occurrence"
    sort = "an equation between two variables needs a declared sort"
    collection = "quantification needs a captured finite collection"
    add("member_values", "OpenBelowSame", shadow)
    add("name_sorts", "Two TwoTested", sort)
    add("name_sorts", "Invent", capture)
    add("name_sorts", "AnyCollection", collection)
    add("premise_order", "Term", collection)
    add("premise_order", "Unknown Circular", NO_SOURCE)

    def binders(stem, names, why):
        add("modules/names/" + stem, names, why)

    for stem, name in (("BareSides", "LawTwo"), ("LoneNames", "LoneTwo")):
        binders(stem, name, sort)
    for stem, name in (("NestedTests", "NamelessNamed"), ("Places", "Renamed Lost")):
        binders(stem, name, "a binder argument disagrees with a local freshness condition")
    binders("AnswerPlaces", "Members MembersOwn", "a value for each member cannot leave out a binder around the test")
    binders("ScopeNames", "StepBoth CallOutside",
            "a condition names a binder that does not stand around it: a rewrite asks below binders only a step on a name and a test of all members")
    binders("ScopeNames", "StepInner", shadow)
    binders("FieldNames", "Constant", "application needs a function type")
    binders("FieldNames", "OnlyBelowValue", NO_SOURCE)
    binders("PlacesMore", "BareArgument BareArgumentUsed",
            "an abstraction as an argument of an undeclared relation needs a sort")
    binders("RestsOfScopes", "Function", NO_SOURCE)
    binders("RestsBelow", "OtherSort OtherSortBody", "a premise binder argument has the wrong sort")
    binders("RestsBelow", "OtherSortResult", "a rewrite binder argument has the wrong sort")
    binders("RightOnlyRest", "Declared Undeclared", capture)
    binders("ScopedSources", "MixedSlots", capture)
    binders("Slots", "ShadowSame ShadowSameOther", "a rewrite pattern repeats a binder argument")
    for stem, mixed, partial in (("Slots", "MixOther", "PartlyInner"), ("SlotsMore", "MixShadow", "ShadowOther")):
        binders(stem, mixed, "a rewrite binder argument has the wrong sort")
        binders(stem, mixed + "Law", "an equation binder argument has the wrong sort")
        binders(stem, partial, capture)
        binders(stem, partial + "Law", EQUATION_SORT)
    binders("Slots", "SwappedPartly", capture)
    binders("WrittenValues", "InsideRenamed", capture)
    binders("WrittenValues", "SameTwice", "the binders around a variable do not supply its arguments")
    subst = "a freshness test names the binder of a substitution"
    binders("WrittenValues", "ExcludedOnly", subst)
    binders("TestsOnValues", "Taken TakenBeside", subst)
    return expected
