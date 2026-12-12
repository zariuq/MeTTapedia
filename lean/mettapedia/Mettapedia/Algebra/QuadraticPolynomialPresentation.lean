module

public import Algebra.QuadraticPolynomialPresentation
public import Mettapedia.Algebra.QuadraticPresentation

/-! The quadratic algebra construction and its preservation laws live in the
standalone inference foundation. This module exposes that canonical API. -/

@[expose] public section
namespace Mettapedia.Algebra.QuadraticPolynomialPresentation
export _root_.Algebra.QuadraticPolynomialPresentation
  (Controls.bad_root_has_no_factor Controls.cubic_coordinates Controls.cubic_remainder aeval_definingPolynomial_iff
   aeval_omega_eq_zero_iff changeGenerator_aeval coordinate_remainder_constant coordinate_remainder_linear
   definingPolynomial definingPolynomial.eq_1 definingPolynomial_degree definingPolynomial_monic
   equivAdjoinRoot equivAdjoinRoot.eq_1 equivAdjoinRoot_algebraMap equivAdjoinRoot_eq_mk
   equivAdjoinRoot_omega equivAdjoinRoot_symm_root existsUnique_factor_iff exists_equiv_adjoinRoot
   exists_equiv_adjoinRoot_iff fromAdjoinRoot fromAdjoinRoot_mk fromAdjoinRoot_root
   from_comp_to mapped_root_relation modByMonicHom_equiv modByMonic_eq_representative
   omega_isRoot representative representative.eq_1 representative_modByMonic
   root_relation toAdjoinRoot toAdjoinRoot.eq_1 toAdjoinRoot_omega
   to_comp_from)
end Mettapedia.Algebra.QuadraticPolynomialPresentation
