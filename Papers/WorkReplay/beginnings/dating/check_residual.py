"""Regression checks for the single roundoff-sensitive reference line."""
import math
from pathlib import Path
from replay import repeated_offer_result


def main():
    line = Path(__file__).with_name("results.txt").read_text().splitlines()[1]
    for err in (0., 2.44e-15, 2.89e-15, 1e-12):
        if repeated_offer_result(err) != line:
            raise AssertionError(err)
    for err in (-1e-18, math.nextafter(1e-12, math.inf), 1e-11, math.nan, math.inf, -math.inf):
        try:
            repeated_offer_result(err)
        except ArithmeticError:
            continue
        raise AssertionError(f"Unexpected pass for error {err!r}")
    print("Residual check passed for four accepted and six rejected values.")


if __name__ == "__main__":
    main()
