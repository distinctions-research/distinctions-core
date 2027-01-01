"""Run every finite check and compare with the recorded results."""
from pathlib import Path
from subprocess import run
from sys import executable

base = Path(__file__).resolve().parent
for name in ("check", "independence", "blocks", "starts", "guards"):
    print(f"\n--- {name}.py ---", flush=True)
    output = run([executable, "-B", str(base / (name + ".py"))],
                 cwd=base, capture_output=True, text=True)
    print(output.stdout, end="")
    if output.returncode:
        raise SystemExit(output.stderr or output.returncode)
    # Exact counts must agree. Leave the last printed digit of optional
    # floating-point illustrations to the platform's math library.
    expected = (base / ("checks.txt" if name == "check" else name + ".txt")).read_text()
    def exact_lines(log):
        return [line for line in log.splitlines()
                if not (line.startswith("D=") and "analytic" in line
                        or line.startswith("h=") and "TV and" in line
                        or line.strip() and line.strip()[0].isdigit() and "." in line)]
    if exact_lines(output.stdout) != exact_lines(expected):
        raise SystemExit(f"Recorded output mismatch for {name}")
print("All programs passed and exact results match the recorded outputs.")
