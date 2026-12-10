"""Replay the exact interval certificates for the planar transition."""

from pathlib import Path
import subprocess
import sys


CERTIFICATES = (
    "second-comparison-check.py",
    "third-comparison-check.py",
    "further-comparisons-check.py",
    "longer-comparisons-check.py",
    "weighted-comparisons-check.py",
    "variance-comparisons-check.py",
    "uniform-deletion-check.py",
)


if __name__ == "__main__":
    directory = Path(__file__).resolve().parent
    for certificate in CERTIFICATES:
        print(certificate, flush=True)
        subprocess.run(
            [sys.executable, "-E", "-B", str(directory / certificate)],
            check=True,
        )
