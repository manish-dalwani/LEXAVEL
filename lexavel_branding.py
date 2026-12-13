"""Resolve Lexavel visual assets in source runs and frozen app bundles."""

import sys
from pathlib import Path


def resource_path(filename):
    """Return a required asset path independent of the process working dir."""
    bundle_root = getattr(sys, "_MEIPASS", None)
    base = Path(bundle_root) if bundle_root else Path(__file__).resolve().parent
    path = base / filename
    if not path.is_file():
        raise FileNotFoundError(f"Required Lexavel asset is missing: {path}")
    return str(path)
