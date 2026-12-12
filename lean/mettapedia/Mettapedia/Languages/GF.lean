module

/-
# Grammatical Framework (GF) Formalization in Lean

Full Czech and English morphology ported from GF Resource Grammar Library.

## Status (2026-02-13)

- **Infrastructure**: Core GF abstractions (Core, Abstract, Concrete)
- **Abstract syntax**: 985 functions, 112 categories (full GF RGL)
- **Czech**: 14 noun paradigms, 5 adj paradigms, verbs, pronouns, numerals, agreement
- **English**: noun paradigms (regular + irregular), verb conjugation (regular + irregular +
  auxiliaries), adjective comparison, sentence construction (tense, aspect, polarity,
  do-support, word order), pronouns, prepositions, conjunctions
- **OSLF bridge**: GF grammars automatically get types via the OSLF pipeline
- **0 sorries**: All proofs via `decide`, `simp`, or `rfl` (sound kernel reduction)

## Usage

```lean
open Mettapedia.Languages.GF.HandCrafted.English.Syntax
open Mettapedia.Languages.GF.HandCrafted.English.Nouns
open Mettapedia.Languages.GF.HandCrafted.English.Verbs

-- "the cat walks"
#eval! linUseCl .Pres .Simul .CPos
  (linPredVP (linDetCN theDefArt (linUseN cat_N)) (predV walk_V))
```

## References

- GF Tutorial: http://www.grammaticalframework.org/
- GF-RGL: gf-rgl/
-/

public import Mettapedia.Languages.GF.HandCrafted.Core
public import Mettapedia.Languages.GF.HandCrafted.Abstract
public import Mettapedia.Languages.GF.HandCrafted.Concrete
public import Mettapedia.Languages.GF.HandCrafted.Czech.Morphology
public import Mettapedia.Languages.GF.HandCrafted.Czech.Declensions
public import Mettapedia.Languages.GF.HandCrafted.Czech.Adjectives
public import Mettapedia.Languages.GF.HandCrafted.Czech.Verbs
public import Mettapedia.Languages.GF.HandCrafted.Czech.Pronouns
public import Mettapedia.Languages.GF.HandCrafted.Czech.Numerals
public import Mettapedia.Languages.GF.HandCrafted.Czech.Agreement
public import Mettapedia.Languages.GF.HandCrafted.Czech.Examples
public import Mettapedia.Languages.GF.HandCrafted.Czech.Properties
public import Mettapedia.Languages.GF.HandCrafted.Czech.Tests
public import Mettapedia.Languages.GF.HandCrafted.Czech.Linearization
public import Mettapedia.Languages.GF.HandCrafted.English.Morphology
public import Mettapedia.Languages.GF.HandCrafted.English.Nouns
public import Mettapedia.Languages.GF.HandCrafted.English.Verbs
public import Mettapedia.Languages.GF.HandCrafted.English.Adjectives
public import Mettapedia.Languages.GF.HandCrafted.English.Syntax
public import Mettapedia.Languages.GF.HandCrafted.English.Pronouns
public import Mettapedia.Languages.GF.HandCrafted.English.Relatives
public import Mettapedia.Languages.GF.HandCrafted.English.Properties
public import Mettapedia.Languages.GF.HandCrafted.English.Linearization
public import Mettapedia.Languages.GF.HandCrafted.English.Examples
public import Mettapedia.Languages.GF.HandCrafted.English.RoundTripCorpus
public import Mettapedia.Languages.GF.HandCrafted.Czech.RoundTripCorpus
public import Mettapedia.Languages.GF.RoundTripRegression
public import Mettapedia.Languages.GF.GFRealSyntaxBridge
public import Mettapedia.Languages.GF.GFAuthorityAudit
public import Mettapedia.Languages.GF.GeneratedBridgeConformance
public import Mettapedia.Languages.GF.ConformanceCertificate
public import Mettapedia.Languages.GF.GFRoundTripTest
public import Mettapedia.Languages.GF.GFRealSyntaxNTTDiagnostics
public import Mettapedia.Languages.GF.GFProjectCoreNTTDiagnostics
@[expose] public section


end
