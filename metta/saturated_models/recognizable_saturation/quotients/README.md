# Finite models of the source and finite quotients of the saturated system

A saturation run that ends without a contradiction gives an algebra of normal forms, usually infinite, in which the
two terms of the question differ. One can then ask for a finite structure in two ways:

1. a finite model of the *source equations* in which the terms differ;
2. a finite *quotient of the normal-form algebra* in which their images differ.

A table answers the second question if it satisfies the rules of the saturated system, including any symbols that
the prover added; its generated part is then the image. If the rules use only the old symbols and follow from the source,
the questions agree. If the prover added symbols, they can differ, even when the added rules say nothing new about the
old symbols.

| case | table | outcome |
|---|---|---|
| `1279_203` | 11 elements, affine | quotient, all elements generated |
| `1110_1629`, `2497_1832` | 25 elements, an affine table over F5 extended by a nonlinear cocycle | quotients, all elements generated |
| `1486_3862`, `2126_3456` | 18 elements, see `../../smallest_models` | quotients, all elements generated |
| third power, `g(X) = f(f(X))` added | 3 elements | exactly one way to add `g` |
| the same with an element too many | 4 elements | a model, but the quotient is its 3-element part |
| exchange, `b(c)` | 2 elements | exactly one way to add `g` |
| exchange, `b(a(c))` | 2 elements | separates in the source, **no** way to add `g` |

The last case is general: `a(b(f(X))) = f(X)` alone has a two-element model with `b(a(c)) != c`. With the rule
`g(f(X)) = X` added there is no new equation between the old terms, and the terms still have different normal forms,
but `b(a(c)) = c` holds in every finite model. The Lean file
`Logic/SaturatedModels/RecognizableSaturation/ExchangeExtension.lean` proves all three statements (`conservative`,
`separation_lost`). The equivalence of finite quotients and generated finite algebras is in
`Logic/SaturatedModels/FiniteImages/Equivalence.lean`.

## Run

    python3 quotients.py                               # the table above, with its own check of termination and critical pairs
    python3 smallest.py                                # all 78 equations with the 18- and 11-element tables
    python3 test_quotients.py                          # 23 changes to rules, tables and terms; also with -O
    python3 quotients.py --certificates DIRECTORY      # files in the format finite_image_cert_v1

`smallest.py` also tests the least sizes: every assignment under which an equation fails in its smallest table must
generate the whole table.
