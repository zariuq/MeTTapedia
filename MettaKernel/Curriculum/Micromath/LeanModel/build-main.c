#include "definitions/challenge-cli.h"
#include "lean-model.h"
#ifdef MM0_QUESTIONS
#include "questions.inc"
static const DefinitionChallenge *catalog(size_t *count) {
  *count=sizeof(questions)/sizeof(*questions);
  return questions;
}
#else
#define catalog lean013_catalog
#endif

int main(int argc,char **argv) {
  return definition_challenge_main(argc,argv,"Lean model",catalog);
}
