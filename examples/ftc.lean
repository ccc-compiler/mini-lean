-- The Fundamental Theorem of Calculus, over an axiomatized real line.
--
-- We take as analytic input:
--   * FTC_part1 (the derivative of the integral is the integrand),
--   * a mean-value-style lemma (a function with zero derivative is constant),
--   * basic algebraic facts about subtraction.
--
-- Part 2 (the integral of a derivative is the net change) is then *derived*.

axiom Real : Type
axiom Real.add : Real → Real → Real
axiom Real.sub : Real → Real → Real
axiom Real.zero : Real
axiom Real.deriv : (Real → Real) → Real → Real
axiom Real.integral : (Real → Real) → Real → Real → Real

axiom deriv_sub (F G : Real → Real) (x : Real) :
    Real.deriv (fun y => Real.sub (F y) (G y)) x =
    Real.sub (Real.deriv F x) (Real.deriv G x)

axiom sub_self (x : Real) : Real.sub x x = Real.zero
axiom sub_zero (x : Real) : Real.sub x Real.zero = x

axiom integral_same (f : Real → Real) (a : Real) :
    Real.integral f a a = Real.zero

-- FTC, part 1: differentiating the definite integral recovers the integrand.
axiom FTC_part1 (f : Real → Real) (a x : Real) :
    Real.deriv (fun y => Real.integral f a y) x = f x

-- Mean value theorem consequence: if F - G has zero derivative everywhere,
-- then F and G change by the same amount on every interval.
axiom deriv_sub_eq_zero_constant (F G : Real → Real)
    (h : (x : Real) → Real.deriv (fun y => Real.sub (F y) (G y)) x = Real.zero)
    (x y : Real) :
    Real.sub (F x) (F y) = Real.sub (G x) (G y)

def antideriv (f : Real → Real) (a : Real) : Real → Real :=
  fun x => Real.integral (fun y => Real.deriv f y) a x

theorem deriv_antideriv (f : Real → Real) (a x : Real) :
    Real.deriv (antideriv f a) x = Real.deriv f x :=
  FTC_part1 (fun y => Real.deriv f y) a x

theorem sub_deriv_zero (f : Real → Real) (a : Real) :
    (x : Real) → Real.deriv (fun y => Real.sub (antideriv f a y) (f y)) x = Real.zero :=
  fun x => by
    rw [deriv_sub (antideriv f a) f x];
    rw [deriv_antideriv f a x];
    rw [sub_self (Real.deriv f x)]

-- FTC, part 2: the integral of a derivative is the net change.
theorem FTC_part2 (f : Real → Real) (a b : Real) :
    Real.integral (fun x => Real.deriv f x) a b =
    Real.sub (f b) (f a) := by
  rw [← sub_zero (antideriv f a b)];
  rw [← integral_same (fun x => Real.deriv f x) a];
  rw [deriv_sub_eq_zero_constant (antideriv f a) f (sub_deriv_zero f a) b a]

#check FTC_part1
#check FTC_part2
