"""The rest of the teaching-source inventory, in curriculum order."""

from sources import COURSE
from collections import OrderedDict

FILES = OrderedDict()


def add(pattern, rung, names, group, key):
    (path,) = COURSE.glob(pattern)
    FILES[path.relative_to(COURSE).as_posix()] = (rung, set(names.split()), group, key)


for n, r, names in [
    (
        "09",
        "10",
        "subst idsub ap ap_id comp ap_comp unifies s01 unify_example unifies_comp occurs occurs_false_ap",
    ),
    ("10", "11", "Neg nd_mono nd_id nd_k nd_and_comm nd_dne_lem hil_id"),
    (
        "11",
        "12",
        "Neg eval valid sat lem_valid dni_valid dne_valid contra_no_model and_neg_unsat closed closed_unsat",
    ),
    ("12", "13", "seq_id seq_mp seq_and_comm seq_imp_trans"),
    ("13", "14", "eval models nd_sound nd_closed_valid"),
    (
        "14",
        "15",
        "Neg nd_cases eval signLit signF vars kalmar setv signLit_setv_true signLit_setv_false map_signLit_setv remove_atoms nd_complete",
    ),
    (
        "15",
        "16",
        "eval vars eval_ext setv allAssign decide_valid dec_taut dec_nontaut dec_peirce allAssign_complete decide_valid_correct",
    ),
    (
        "FEAT",
        "18",
        "idp use_large use_small compose_compute same same_nat same_bool same_pair ltac_demo1 ltac_demo2 ltac_demo3",
    ),
]:
    add("Coq/" + ("ICL" + n if n != "FEAT" else "FEAT01") + "*.v", r, names, "rocq", n)

for n, r, names in [
    (
        "07",
        "17",
        "myId myId_eq log2 log2_one addRec addRec_zero addRec_succ conv_add_zero",
    ),
    ("08", "18", "instance#1 instance#2 tell instance#3 op_comm instance#4 getPoint"),
    (
        "09",
        "19",
        "safeDiv chain opt_left_id opt_right_id opt_assoc Res.bind instance#1 incr",
    ),
    (
        "10",
        "20",
        "imp_trans and_comm' or_comm' zero_add' add_zero' lt_succ exists_three calc_cong",
    ),
    ("11", "21", "conv_in_hyp conv_in_hyp2 conv_goal"),
    ("12", "22", "example#1 example#2 example#3 example#4"),
    ("13", "23", "sameParity QP par example#1 example#2 example#3 example#4"),
    ("14", "24", "example#1 example#2 example#3 example#4"),
    ("15", "25", "ImpredTrue example#1 BigProp eq_of_iff em' fun_ext"),
    (
        "16",
        "26",
        "shiftAbove shift subst shift_keeps_bound_var_under_lam shift_moves_free_var_under_lam subst_hits_target subst_skips_bound_var_under_lam subst_traverses_application",
    ),
    ("01", "03", "negb andb double"),
    ("05", "08", "myAdd myLength"),
    ("06", "07", "sigmaPair witnessThree Vec.head v123"),
]:
    add("Lean/" + n + "_*.lean", r, names, "lean", n)

for n, r, names in [
    ("01", "38", "state empty update aeval beval prog"),
    ("02", "39", "state empty update aeval beval assertion hoare"),
    ("03", "40", "value"),
    ("04", "41", "subst context empty update"),
    ("05", "42", "subst context empty update"),
]:
    add("ProgramVerification/CoqPLF/PV" + n + "*.v", r, names, "pv", n)
add(
    "ProgramVerification/Lean/01*.lean",
    "37",
    "rev rev_append rev_rev length_append doublePos Vec.map v3 v3'",
    "pvlean",
    "",
)
add(
    "ProgramVerification/HOL4CakeML/*Script.sml",
    "38",
    "dbl_def dbl_two dbl_add",
    "pvhol",
    "",
)
DK = "hol_self_imp hol_k two rfl_z id_o NatRec plus plus_z_z natrec_z J j_refl_z hotg_mem hotg_sym_from_axioms"
add("DeduktiLambdapi/10*_lf_positive.dk", "17", DK + " El", "dk", "")
add("DeduktiLambdapi/10_kernel_curriculum_positive.dk", "17", DK, "dk", "")
add(
    "Micromath/MmEquality.dk",
    "36",
    "prf Op first second compose holds identical reverse proj1 proj2 refl definition sub1 sub2",
    "dk",
    "",
)
add("MM0/EqualitySharing.mmu", "35", "point eq eq_refl eq_trans", "mm0", "")
for ext, names in [
    ("lean", "imp_id and_elim_l ex_falso eq_refl_ex cong pair_proj"),
    ("mg", "False and eq imp_id and_elim_l ex_falso eq_refl_set"),
    ("v", "imp_id and_elim_l ex_falso eq_refl_ex cong pair_proj"),
]:
    add("CrossSmoke/smoke." + ext, "01", names, "cross", "")


def check(file, work):
    _, expected, group, key = FILES[file]
    if group == "rocq":
        from later_rocq import check
    elif group == "lean":
        from lean_finish import chapter as check
    elif group == "pv":
        from pv_finish import check
    elif group in ("pvlean", "pvhol"):
        from pv_other import lean, hol

        return (lean if group == "pvlean" else hol)(work)
    elif group == "dk":
        from dk_finish import check

        key = file
    elif group == "mm0":
        from mm0_finish import check

        return check(work)
    else:
        from cross_finish import check

        key = file
    return check(key, work)
