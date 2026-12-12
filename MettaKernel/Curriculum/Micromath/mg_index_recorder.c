/* Observation-only build of the normal Megalodon executable. A const copy of
   every consumed occurrence is taken before the original commit runs. */
#define _GNU_SOURCE
#include "tcalc.h"
#include "tisa/tc_theory_inspect.h"
#include <stdio.h>
#include <stdlib.h>

static bool record_commit(const TcPreparedStep *,TcAdmissionReceipt *);
#define tc_commit_prepared record_commit
#define main mg_recorded_main
#undef _POSIX_C_SOURCE
#undef _XOPEN_SOURCE
#include "mg_tcalc.c"
#undef tc_commit_prepared
#undef main

static FILE *recording;
static bool reflected;
static void check_record(bool ok) {
  if (!ok) { fputs("incomplete structural receipt\n",stderr); exit(2); }
}

static const char *sort_label(unsigned s) {
  if (s==(unsigned)mg->S_INT) return "Nat";
  if (s==(unsigned)mg->S_TPL) return "Types";
  if (s==(unsigned)mg->S_TML) return "Hyps";
  if (s==(unsigned)mg->S_TM) return "Tm";
  if (s==(unsigned)mg->S_TP) return "Tp";
  if (s==(unsigned)mg->S_CTX) return "Ctx";
  if (s==(unsigned)mg->S_INDEX) return "Index";
  if (s==(unsigned)mg->S_THM) return "Judgment";
  check_record(false); return NULL;
}
static const char *known_ctor(unsigned h) {
  struct Tag { int c; const char *name; };
  const struct Tag tags[]={
    {mg->C_INT_ZERO,"Z"},{mg->C_INT_DIGIT[0],"O"},{mg->C_INT_DIGIT[1],"E"},
    {mg->C_SUCCESSOR,"Succ"},{mg->C_HELPER_LT,"LT"},
    {mg->C_HELPER_TPL_LOOKUP,"TpsNth"},{mg->C_HELPER_TML_LOOKUP,"TmsNth"},
    {mg->C_TP_VAR,"TV"},{mg->C_PLAIN_WF,"WF"},{mg->C_TP_PROP,"Prop"},{mg->C_TM_DB,"DB"},{mg->C_TPLC,"TpCons"},{mg->C_TPLN,"TpNil"},
    {mg->C_TMLC,"HypCons"},{mg->C_TMLN,"HypNil"},{mg->C_CTX,"Ctx"},{mg->C_THM,"Thm"}
  };
  for (size_t j=0;j<sizeof tags/sizeof *tags;++j) if (tags[j].c==(int)h) return tags[j].name;
  return NULL;
}
static void term(Term t) {
  uint8_t k; uint32_t head; int arity; const Term *a;
  tc_node(t,&k,&head,&arity,&a);
  if (k==K_VAR) { fprintf(recording,"[\"V\",%u]",head); return; }
  check_record(t && k==K_APP);
  const char *label=known_ctor(head); check_record(label!=NULL);
  fprintf(recording,"[\"%s\"",label);
  for (int j=0;j<arity;++j) { fputc(',',recording); term(a[j]); }
  fputc(']',recording);
}
static void reflected_pats(const Pat *p,unsigned n) {
  fputc('[',recording);
  for (unsigned j=0;j<n;++j) {
    fprintf(recording,"%s[%u,",j?",":"",p[j].space); term(p[j].t); fputc(']',recording);
  }
  fputc(']',recording);
}
static void table(void) {
  int ids[16]; int n=tc_space_publishers(SPACE_INDEX,ids,14);
  check_record(n==14 && tc_inspect_space_protected(SPACE_INDEX) &&
               tc_space_import_heads(SPACE_INDEX,NULL,0)==-1);
  fprintf(recording,"{\"event\":\"table\",\"space\":%d,\"query\":%d,\"thm\":%d,\"hyp_rule\":%d,\"wf_rule\":%d,\"publishers\":[",
          SPACE_INDEX,SPACE_QUERY,SPACE_THM,mg->R_HYP,mg->R_WF_VAR);
  for (int j=0;j<n;++j) fprintf(recording,"%s%d",j?",":"",ids[j]);
  fputs("],\"constructors\":[",recording);
  bool comma=false;
  for (int h=0;h<tc_inspect_con_count();++h) {
    const char *label=known_ctor((unsigned)h);
    if (!label) continue;
    TcInspectCon con;
    check_record(tc_inspect_con(h,&con) && !con.ndum && !con.isdef && !con.abound && !con.retdeps);
    fprintf(recording,"%s[%d,\"%s\",\"%s\",[",comma?",":"",h,label,sort_label(con.sort));
    for (unsigned j=0;j<con.arity;++j)
      fprintf(recording,"%s\"%s\"",j?",":"",sort_label(con.asort[j]));
    fputs("]]",recording); comma=true;
  }
  fputs("]}\n",recording);
  ids[n++]=mg->R_HYP; ids[n++]=mg->R_WF_VAR;
  for (int j=0;j<n;++j) {
    TcInspectRule reflect;
    check_record(tc_inspect_rule(ids[j],&reflect,NULL));
    const Rule *r=&reflect.decl_rule;
    fprintf(recording,"{\"event\":\"rule\",\"id\":%d,\"barred\":%d,\"fn\":%d,\"holes\":[",
            ids[j],tc_rule_barred(ids[j]),tc_rule_fns(ids[j],NULL,0));
    for (int h=0;h<reflect.nvars;++h) {
      TcInspectHole hole=reflect.holes[h];
      fprintf(recording,"%s[\"%s\",%u,%" PRIu64 "]",h?",":"",sort_label(hole.sort),hole.bound,hole.avoid);
    }
    fprintf(recording,"],\"inputs\":%" PRIu64 ",\"fresh\":%d,"
            "\"absent\":%u,\"count\":%u,\"tell\":%u,\"neq\":%u,\"birth\":%u,"
            "\"extra\":%u,\"op\":%u,\"guard\":%u,\"take\":",r->inputs,r->fresh,
            r->nabsent,r->ncount,r->ntell,r->nneq,r->birth_law,r->nmake_extra,r->nop,r->nguard);
    reflected_pats(r->take,r->ntake); fputs(",\"keep\":",recording);
    reflected_pats(r->keep,r->nkeep); fputs(",\"make\":",recording);
    reflected_pats(&r->make,1); fputs("}\n",recording);
  }
  reflected=true;
}

static bool record_commit(const TcPreparedStep *step,TcAdmissionReceipt *receipt) {
  if (!reflected) table();
  TcInspectRule info;
  check_record(tc_inspect_rule(step->rule,&info,NULL));
  const Rule *r=&info.decl_rule;
  if (r->make.space!=SPACE_INDEX && step->rule!=mg->R_HYP && step->rule!=mg->R_WF_VAR) return tc_commit_prepared(step,receipt);
  Term taken[4];
  for (int i=0;i<r->ntake;++i) {
    check_record(tc_alive(step->take[i]) && tc_occ_space(step->take[i])==tc_space_term(SPACE_QUERY));
    taken[i]=tc_term(step->take[i]);
  }
  bool ok=tc_commit_prepared(step,receipt);
  if (!ok) return false;
  check_record(receipt->admitted && receipt->rule==step->rule && receipt->nextra==0 &&
               tc_alive(receipt->out) && tc_term(receipt->out)==receipt->out_term &&
               tc_occ_space(receipt->out)==tc_space_term(r->make.space));
  fprintf(recording,"{\"event\":\"%s\",\"rule\":%d,\"out\":%u,\"take\":[",
          r->make.space==SPACE_INDEX ? "index" : step->rule==mg->R_HYP ? "hyp" : "wf",step->rule,receipt->out);
  for (int i=0;i<r->ntake;++i) {
    check_record(!tc_alive(step->take[i]));
    fprintf(recording,"%s[%u,",i?",":"",step->take[i]); term(taken[i]); fputc(']',recording);
  }
  fputs("],\"keep\":[",recording);
  for (int i=0;i<r->nkeep;++i) {
    check_record(tc_alive(step->keep[i]) && tc_occ_space(step->keep[i])==tc_space_term(SPACE_INDEX));
    fprintf(recording,"%s%u",i?",":"",step->keep[i]);
  }
  fputs("],\"bindings\":[",recording);
  bool comma=false;
  for (int i=0;i<info.nvars;++i) if ((r->inputs>>i)&1u) {
    check_record(step->inst!=NULL);
    fprintf(recording,"%s[%d,",comma?",":"",i); term(step->inst[i]); fputc(']',recording); comma=true;
  }
  fputs("],\"made\":",recording); term(receipt->out_term);
  fputs("}\n",recording);
  return true;
}

int main(int argc,char **argv) {
  if (argc!=2) { fputs("usage: mg-index-recorder RECEIPT.jsonl\n",stderr); return 2; }
  /* Preserve the recorder's own arguments if the CLI stack guard re-execs. */
  tc_stack_guard(argv);
  recording=fopen(argv[1],"w");
  if (!recording) return 2;
  char *args[]={argv[0],"--live",NULL};
  int result=mg_recorded_main(2,args);
  return fclose(recording)==0 ? result : 2;
}
