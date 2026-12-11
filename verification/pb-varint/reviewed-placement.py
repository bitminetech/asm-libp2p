"""Validate the exact reviewed protobuf varint source transition before excluding its paths."""

import json
from pathlib import Path

PLACEMENT_MANIFEST = Path("verification/pb-varint/reviewed-placement.json")


def exclusions(repo, revision, git):
    manifest = repo / PLACEMENT_MANIFEST
    if not manifest.is_file():
        return []
    files = json.loads(manifest.read_text())
    for path, expected in files.items():
        actual = git(repo, "ls-tree", revision, "--", path)
        if actual != f"{expected}\t{path}":
            raise SystemExit(f"{path}: differs from the reviewed placement source")
    return [f":(exclude){path}" for path in (*files, str(PLACEMENT_MANIFEST))]
