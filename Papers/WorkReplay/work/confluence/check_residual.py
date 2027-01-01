"""Exercise both observed solver outputs and each late-time boundary."""
import math
from replay import late_gap_report


def main():
    observed = [
        (8.44e-15, 1.93e-13, 5.48e-13),
        (1.64e-14, 2.01e-13, 5.56e-13),
        (3.89e-12, 3.67e-13, 1.08e-12),
        (3.91e-12, 3.46e-13, 1.06e-12),
    ]
    expected = "  max gap errors at t=60,120,240 each <= 1e-11"
    for errors in [*observed, (0., 1e-11, 0.)]:
        if late_gap_report(*errors) != expected:
            raise AssertionError(errors)
    for i in range(3):
        for bad in (-1e-18, math.nextafter(1e-11, math.inf), 1e-10,
                    math.nan, math.inf, -math.inf):
            errors = [0., 0., 0.]
            errors[i] = bad
            try:
                late_gap_report(*errors)
            except ArithmeticError:
                continue
            raise AssertionError(f"Unexpected pass for {errors!r}")
    print("Late gap checks passed for five accepted and eighteen rejected triples.")


if __name__ == "__main__":
    main()
