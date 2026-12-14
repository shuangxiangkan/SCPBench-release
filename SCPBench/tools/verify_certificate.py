#!/usr/bin/env python3
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))

from scpbench.verifier import VerificationError, verify_certificate


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args(argv)

    try:
        certificate = json.loads(args.certificate.read_text(encoding="utf-8"))
        result = verify_certificate(certificate)
    except (OSError, json.JSONDecodeError, VerificationError) as exc:
        print(f"FAIL {args.certificate}: {exc}", file=sys.stderr)
        return 1

    print(f"PASS {result.benchmark_id}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
