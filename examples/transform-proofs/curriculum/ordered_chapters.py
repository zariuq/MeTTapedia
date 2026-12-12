"""Named source gates for the Rocq, HOL4, HOTG and PLFA teaching files."""

# A source file may also introduce types and axioms. The inventory enumerates
# these particular declaration kinds; readback checks every name below.
FILES = {
    "Coq/ICL01_types_functions.v": (
        "03",
        "negb andb orb negb_negb andb_com orb_com plus plus_O_l plus_S_l plus_O_r plus_assoc fst snd surjective_pairing app length app_nil_r app_assoc length_app head head_cons",
    ),
    "Coq/ICL02_propositions_proofs.v": (
        "04",
        "imp_refl imp_trans modus_ponens and_intro and_comm' or_comm' False_elim double_neg_intro leibniz ex_intro_example ex_elim even_4 not_not_classical",
    ),
    "Coq/ICL03_def_vs_prop_equality.v": (
        "05",
        "conv_compute conv_beta true_neq_false O_neq_S S_inj eqb eqb_true_iff cantor",
    ),
    "Coq/ICL04_induction_recursion.v": (
        "02",
        "add_0_r add_succ_r add_comm add_assoc double double_compute double_spec strong_induction",
    ),
    "Coq/ICL05_truthvalue_elim_restriction.v": (
        "06",
        "or_comm_prop pick bool_value is_true negb_true and_proj ex_not_forall_not bool_dec' is_true_dec",
    ),
    "Coq/ICL06_sum_sigma.v": (
        "07",
        "nat_eq_dec nat_eqb nat_eqb_22 nat_eqb_23 four_witness sig_val sig_val_four sig_cert nat_eqb_refl sumbool_and dep dep_fst dep_snd",
    ),
    "Coq/ICL07_inductive_predicates.v": (
        "08",
        "even_4 even_plus le_0_n le_trans even_SS_inv not_even_1 double even_double le_refl le_n_S",
    ),
    "Coq/ICL08_lists.v": (
        "09",
        "app_nil_r' app_assoc' length_app' rev' rev_app_distr' rev_involutive' length_rev' in_app' map_app' length_map' map_map' in_map' fold_sum",
    ),
    "HOL/HOL01_logicScript.sml": (
        "04",
        "imp_id and_comm_thm or_comm_thm demorgan arith_decide simp_zero",
    ),
    "HOL/HOL02_inductionScript.sml": ("37", "add_comm_ind length_append rev_rev"),
    "HOL/HOL03_definitionsScript.sml": ("32", "dbl_def dbl_two tsize_def tsize_node ev_ss0"),
    "HOL/HOL04_higher_orderScript.sml": ("33", "pred_mono select_intro"),
    "HOL/HOL05_classicalScript.sml": ("34", "excluded_middle double_neg peirce"),
    "HOL/HOL06_lcf_kernelScript.sml": ("01", "refl_ex imp_id_kernel beta_ex"),
    "Megalodon/01_basics.mg": (
        "04",
        "True False not and or TrueI andI andEL andER orIL orIR FalseE",
    ),
    "Megalodon/02_tactics.mg": (
        "20",
        "True False not and or iff eq ex test_let test_assume andI test_apply test_prove test_claim test_rewrite test_witness test_reflexivity test_symmetry",
    ),
    "Megalodon/03_sets.mg": (
        "27",
        "True False not and or iff eq neq ex Subq iffI iffEL EmptyE Subq_ref Subq_tra PowerI PowerE Empty_Subq",
    ),
    "Megalodon/04_extensionality_choice.mg": (
        "28",
        "True False not and eq ex Subq Subq_refl set_ext_self no_self_mem",
    ),
    "Megalodon/05_tg_universe.mg": (
        "29",
        "True False not and eq Subq univ_power_self univ_power_power univ_union_power",
    ),
    "Megalodon/06_pairing_singletons.mg": (
        "30",
        "pair_l_in_binunion pair_r_in_binunion binunion_self choice_witness succ_two_nat two_in_omega",
    ),
    "Megalodon/07_separation_replacement.mg": (
        "31",
        "repl_image repl_elem sep_is_subq ordsucc_self succ_succ_nat zero_in_succ succ_nat_by_induction",
    ),
    "PLFA/plfa.part1.Induction": (
        "02",
        "(anonymous) +-assoc +-assoc-0 +-assoc-1 +-assoc-2 +-identityʳ +-suc +-comm +-rearrange +-assoc′ +-identity′ +-suc′ +-comm′",
    ),
}
INDEX = {path: (rung, set(names.split())) for path, (rung, names) in FILES.items()}


def check(path, work):
    from course_replay import rocq
    from hol_chapter import check as hol
    from hotg_chapter import check as hotg
    from plfa_chapter import check as plfa

    family, file = path.split("/")
    if family == "Coq":
        actual = rocq(file[3:5], work)
    elif family == "HOL":
        actual = hol(file[3:5], work)
    elif family == "Megalodon":
        actual = hotg(file[:2], work)
    elif family == "PLFA":
        actual = plfa(work)
    else:
        raise ValueError(family)
    if path == "Coq/ICL01_types_functions.v":
        from chapter_controls import check as controls

        controls(work)
    expected = INDEX[path][1]
    if set(actual) != expected or len(actual) != len(expected):
        raise ValueError(
            f"{path}: gated statements differ from inventory: {set(actual) ^ expected}"
        )
    return actual
