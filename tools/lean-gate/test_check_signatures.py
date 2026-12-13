"""Tests for check_signatures.py's own logic (the Lean run itself is exercised by CI)."""

import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_signatures as cs  # noqa: E402

BASE = Path(__file__).resolve().parent / "signatures" / "sprint12.tsv"


def test_baseline_covers_all_eight_modules_and_both_axiom_shapes():
    rows = BASE.read_text(encoding="utf-8").splitlines()
    mods = {r.split("\t")[0] for r in rows}
    assert mods == set(cs.MODULES) and len(rows) == 209
    assert any(
        "native_decide.ax_1_1" in r for r in rows
    )  # the #582 entry is in the baseline
    assert not any("sorryAx" in r for r in rows)


def test_hygiene_names_are_normalised():
    a = "x._@.before.Sprint12-Inherited.Elements.3572494044._hygCtx._hyg.38 : T"
    b = "x._@.after.Sprint12-Inherited.Elements.3572494044._hygCtx._hyg.38 : T"
    assert cs.normalise(a) == cs.normalise(b)


@pytest.mark.parametrize(
    "mutate",
    [
        lambda t: t.replace("\ttheorem\t", "\tdef\t", 1),  # a kind change
        lambda t: t.replace("[]\n", "[propext]\n", 1),  # an axiom change
        lambda t: "\n".join(t.splitlines()[1:]) + "\n",  # a removed declaration
        lambda t: t + "Elements\textra\tdef\t[]\tNat\t[]\n",  # an added declaration
        lambda t: t.replace("Nat\t[]", "Int\t[]", 1),  # a type change
    ],
)
def test_every_kind_of_signature_change_is_a_diff(mutate):
    base = BASE.read_text(encoding="utf-8")
    assert cs.compare(base, base) == []
    assert cs.compare(base, mutate(base)) != []


def test_a_failing_dump_is_a_failure_not_an_empty_diff(tmp_path):
    fake = tmp_path / "lean"
    fake.write_text("#!/bin/sh\necho 'error: boom' >&2\nexit 1\n")
    fake.chmod(0o755)
    with pytest.raises(SystemExit, match="FAILED"):
        cs.dump(str(fake), str(tmp_path), "Elements")
    empty = tmp_path / "lean2"
    empty.write_text("#!/bin/sh\nexit 0\n")
    empty.chmod(0o755)
    with pytest.raises(SystemExit, match="FAILED"):
        cs.dump(str(empty), str(tmp_path), "Elements")
