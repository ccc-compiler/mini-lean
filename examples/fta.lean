-- The Fundamental Theorem of Algebra.
--
-- Complex analysis is entered through Liouville's theorem: a bounded entire
-- function is constant.  From there the classical argument is:
--
--   * if a polynomial has no root, then 1/p is entire and bounded,
--   * so 1/p is constant by Liouville,
--   * hence p is constant, contradicting the non-constancy assumption.
--
-- The analytic input (Liouville, entire/boundedness of 1/p) is axiomatized;
-- the conclusion is *derived*.

axiom Complex : Type
axiom Complex.zero : Complex
axiom Complex.inv : Complex → Complex

axiom Polynomial : Type
axiom Polynomial.eval : Polynomial → Complex → Complex

axiom IsConstant (f : Complex → Complex) : Prop
axiom Entire (f : Complex → Complex) : Prop
axiom Bounded (f : Complex → Complex) : Prop
axiom Nonconstant (p : Polynomial) : Prop

axiom poly_entire (p : Polynomial) :
    Entire (fun z => Polynomial.eval p z)

axiom poly_inv_entire (p : Polynomial)
    (h : (z : Complex) → Not (Eq Complex (Polynomial.eval p z) Complex.zero)) :
    Entire (fun z => Complex.inv (Polynomial.eval p z))

axiom poly_inv_bounded (p : Polynomial)
    (h : (z : Complex) → Not (Eq Complex (Polynomial.eval p z) Complex.zero)) :
    Bounded (fun z => Complex.inv (Polynomial.eval p z))

axiom liouville (f : Complex → Complex) : Entire f → Bounded f → IsConstant f

axiom inv_constant (f : Complex → Complex) :
    IsConstant (fun z => Complex.inv (f z)) → IsConstant f

axiom nonconstant_not_constant (p : Polynomial) :
    Nonconstant p → Not (IsConstant (fun z => Polynomial.eval p z))

-- Every complex polynomial is either constant or has a root.
theorem FTA_or (p : Polynomial) :
    Or (IsConstant (fun z => Polynomial.eval p z))
       (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero)) :=
  classical (Or (IsConstant (fun z => Polynomial.eval p z))
    (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero)))
    (fun h : (Not (Or (IsConstant (fun z => Polynomial.eval p z))
      (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero)))) =>
      let hno : (z : Complex) → Not (Eq Complex (Polynomial.eval p z) Complex.zero) :=
        fun z hz => h (Or.inr
          (IsConstant (fun z => Polynomial.eval p z))
          (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
          (Exists.intro Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero) z hz));
      let hent := poly_inv_entire p hno;
      let hbnd := poly_inv_bounded p hno;
      let hconst := liouville (fun z => Complex.inv (Polynomial.eval p z)) hent hbnd;
      h (Or.inl
        (IsConstant (fun z => Polynomial.eval p z))
        (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
        (inv_constant (fun z => Polynomial.eval p z) hconst)))

-- Fundamental Theorem of Algebra: every non-constant complex polynomial has a
-- root in the complex numbers.
theorem FTA (p : Polynomial) (h : Nonconstant p) :
    Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero) :=
  Or.elim
    (IsConstant (fun z => Polynomial.eval p z))
    (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
    (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
    (FTA_or p)
    (fun hc => False.elim
      (Exists Complex (fun z => Eq Complex (Polynomial.eval p z) Complex.zero))
      (nonconstant_not_constant p h hc))
    (fun hr => hr)

#check FTA
