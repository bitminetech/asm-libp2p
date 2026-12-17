#!/usr/bin/env python3
"""Verify the UDP constructor using its own linked layouts and reset edge."""
import runpy
from pathlib import Path

if __name__ == "__main__":
    runpy.run_path(str(Path(__file__).resolve().parents[1] / "shell-socket/check-linked.py"))["main"](True)
