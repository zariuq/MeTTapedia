/* Hook called after declaration admission in the local observer build. The
   emitted root and type are taken from the native TYPED occurrences. */
static bool course_print_term(FILE *out, Term t, unsigned depth) {
    uint8_t kind;
    uint32_t head;
    int arity;
    const Term *a;
    tc_node(t, &kind, &head, &arity, &a);
    if (t == dk->T_TYPE) { fputs("Type", out); return true; }
    if (t == dk->T_KIND) { fputs("Kind", out); return true; }
    if ((int)head == dk->C_TM_CONST) {
        const DkSym *sym = &dk->syms[meta_of(t)->uval];
        if (sym->module != dk->g_cur_module) fprintf(out, "%s.", dk->g_modules[sym->module]);
        fprintf(out, "%.*s", (int)sym->len, sym->text);
        return true;
    }
    if ((int)head == dk->C_TM_DB) {
        uint32_t index = int_val(a[0]);
        if (index >= depth) return false;
        fprintf(out, "v%u", depth - index - 1);
        return true;
    }
    if ((int)head == dk->C_TM_AP) {
        fputc('(', out);
        if (!course_print_term(out, a[0], depth)) return false;
        fputc(' ', out);
        if (!course_print_term(out, a[1], depth)) return false;
        fputc(')', out);
        return true;
    }
    if ((int)head == dk->C_TM_LAM || (int)head == dk->C_TM_PI) {
        fprintf(out, "(v%u", depth);
        if (a[0] != dk->T_NONE) {
            fputs(" : ", out);
            if (!course_print_term(out, a[0], depth)) return false;
        }
        fputs((int)head == dk->C_TM_LAM ? " => " : " -> ", out);
        if (!course_print_term(out, a[1], depth + 1)) return false;
        fputc(')', out);
        return true;
    }
    return false;
}
static void course_observe(uint32_t sid, DkDeclKind decl_kind, Occ formation, Occ proof) {
    const char *selected = getenv("COURSE_EXPORT_MODULE");
    if (!selected || strcmp(dk->g_modules[dk->g_cur_module], selected)) return;
    uint8_t kind;
    uint32_t head;
    int arity;
    const Term *a;
    tc_node(tc_term(formation), &kind, &head, &arity, &a);
    if ((int)head != dk->C_TYPED || arity != 3 || a[0] != dk->T_CTX_NIL) abort();
    Term type = a[1];
    const DkSym *sym = &dk->syms[sid];
    static FILE *out;
    if (!out) {
        out = fopen(getenv("COURSE_EXPORT_FILE"), "w");
        if (!out) abort();
    }
    const char *prefix = decl_kind == DK_THEOREM ? "thm " :
        (decl_kind == DK_DEFINITION || decl_kind == DK_DEFINABLE) ? "def " : "";
    fprintf(out, "%s%.*s : ", prefix, (int)sym->len, sym->text);
    if (!course_print_term(out, type, 0)) abort();
    if (proof) {
        tc_node(tc_term(proof), &kind, &head, &arity, &a);
        if ((int)head != dk->C_TYPED || arity != 3 || a[0] != dk->T_CTX_NIL || a[2] != type) abort();
        fputs(" := ", out);
        if (!course_print_term(out, a[1], 0)) abort();
    }
    fputs(".\n", out);
}
