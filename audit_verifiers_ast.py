"""
Independent AST and Static Purity Audit for C_57b Dual Verifiers (V1 & V2).

Verifies:
1. Zero float literals (ast.Constant with float/complex) in V1 and V2.
2. Zero ast.Div ('/') operators in V1 and V2 (only exact floor division '//' allowed).
3. Zero ast.Assert statements in V1 and V2 (safe under python -O).
4. Zero banned imports or builtin/attribute calls (float, math, cmath, decimal,
   numpy, scipy, mpmath, ctypes, eval, exec, etc.).
5. Strict V2 orthogonality: ZERO fractions, ZERO math, ZERO array imports in V2.
6. Zero shared non-'main' top-level def/class names between V1 and V2.
7. Zero carriage returns (CR=0), zero em dashes (U+2014), zero en dashes (U+2013).
"""

import ast
import os
import sys

BANNED_IMPORTS_ALL = {
    "math", "cmath", "decimal", "numpy", "scipy", "mpmath", "sympy",
    "ctypes", "subprocess", "urllib", "http", "socket", "pickle", "marshal",
}
BANNED_IMPORTS_V2_EXTRA = {"fractions", "array"}
BANNED_NAMES = {"float", "complex", "eval", "exec", "compile", "__import__"}


def audit_file(path: str, is_v2: bool) -> set[str]:
    with open(path, "rb") as fh:
        raw = fh.read()
    if b"\r" in raw:
        raise AssertionError(f"{path}: contains CR bytes (must be LF-only)")
    text = raw.decode("utf-8")
    if "\u2014" in text:
        raise AssertionError(f"{path}: contains forbidden em dash U+2014")
    if "\u2013" in text:
        raise AssertionError(f"{path}: contains forbidden en dash U+2013")

    tree = ast.parse(text, filename=path)
    banned_imports = set(BANNED_IMPORTS_ALL)
    if is_v2:
        banned_imports |= BANNED_IMPORTS_V2_EXTRA

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"{path}:{node.lineno}: forbidden float/complex literal {node.value!r}")
        if isinstance(node, ast.Div):
            raise AssertionError(f"{path}: forbidden ast.Div ('/') operator")
        if isinstance(node, ast.Assert):
            raise AssertionError(f"{path}:{node.lineno}: forbidden ast.Assert (must survive python -O)")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in banned_imports:
                    raise AssertionError(f"{path}:{node.lineno}: forbidden import {alias.name!r}")
        if isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in banned_imports:
                raise AssertionError(f"{path}:{node.lineno}: forbidden import-from {node.module!r}")
        if isinstance(node, ast.Name) and node.id in BANNED_NAMES:
            raise AssertionError(f"{path}:{node.lineno}: forbidden identifier {node.id!r}")

    top_defs = set()
    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if node.name != "main":
                top_defs.add(node.name)
    return top_defs


def main() -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    v1_path = os.path.join(here, "verify_c57b_v1.py")
    v2_path = os.path.join(here, "verify_c57b_v2.py")

    v1_defs = audit_file(v1_path, is_v2=False)
    v2_defs = audit_file(v2_path, is_v2=True)
    shared = v1_defs & v2_defs
    if shared:
        raise AssertionError(f"Shared non-main top-level defs between V1 and V2: {sorted(shared)}")

    print(f"AST AUDIT PASS | V1_defs={len(v1_defs)} V2_defs={len(v2_defs)} shared_non_main=0 | "
          f"floats=0 ast_Div=0 assert=0 banned_imports=0 CR=0 em=0 en=0")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
