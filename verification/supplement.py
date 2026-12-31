"""Stage the revised proofs and the modules they actually use."""
from pathlib import Path
import re
import shutil

if __package__:
    from . import replay
else:
    import replay


def stage(root, dest, entry=None):
    """Build a new umbrella without changing the paper's proof library."""
    lean = root / "lean"
    addons = root / "verification/supplement"
    names = []
    for p in sorted(addons.glob("*.lean")):
        if p.is_symlink() or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", p.stem):
            raise ValueError("Unexpected supplement file")
        names.append("QGCT.Supplement." + p.stem)
    if not names:
        raise ValueError("Missing supplement modules")
    if any(dest.iterdir()):
        raise ValueError("Expected an empty replay directory")
    for f in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        shutil.copyfile(lean / f, dest / f)
    (dest / "QGCT.lean").write_text("module\n\n" + "".join(
        f"public import {name}\n" for name in names), encoding="utf-8")
    if entry and entry not in names:
        raise ValueError("Missing solution module")
    todo, seen = [entry] if entry else names.copy(), set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        if name == "QGCT":
            raise ValueError("Import the required modules, not the umbrella")
        seen.add(name)
        relative = Path(name.replace(".", "/") + ".lean")
        src = addons / relative.name if name in names else lean / relative
        if src.is_symlink() or not src.is_file():
            raise ValueError(f"Invalid source {src}")
        target = dest / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(src, target)
        todo.extend(replay.local_imports(target))
    if set(names) - seen:
        raise ValueError("Unreachable supplements: " + str(sorted(set(names) - seen)))
    return {**replay.source(dest), "supplements": names}
