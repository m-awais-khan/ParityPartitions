# ParityPartitions

**Authors:** Awais Khan (`awais.khan.dot@gmail.com`), Ali Wahaj Soofi (`awahaj101@gmail.com`), and Zunair Shahzad (`mzunairshahzad9@gmail.com`) — Independent Researchers, Lahore, Pakistan

Elementary, effective, and **machine-verified (pure Lean 4 v4.14.0, no Mathlib)** proof resolving two open problems from Alanazi, Kalita, Mahanta, and Saikia (*"Inequalities and parity biases involving partitions with parts separated by parity"*, arXiv:2611.38934, 2026) under Convention (A):

- **Theorem 1.1 (Conjecture 10.3(a) & Remark 10.4):**
  $p(m) > 4\,q_{od}^{eu}(2m)$ for all $m \ge 1$, hence $q_{eu}^{od}(n) > 5\,q_{od}^{eu}(n)$ for all even $n \ge 2$.
- **Theorem 1.2 (Complete Resolution of Remark 10.6):**
  $q_{eu}^{od}(n) > 5\,q_{od}^{eu}(n)$ for all odd $n \ge 61$, while $q_{eu}^{od}(n) \le 5\,q_{od}^{eu}(n)$ for all odd $1 \le n \le 59$.
- **Corollary 1.3 (Complete Classification):**
  For every integer $n \ge 1$, $q_{eu}^{od}(n) > 5\,q_{od}^{eu}(n) \iff (n \ge 2 \text{ is even}) \lor (n \ge 61 \text{ is odd})$.
- **Proposition 1.4:**
  Exact bijective formulas for $q_{eu}^{od}(2m)$ and $q_{eu}^{od}(2m+1)$, yielding $q_{eu}^{od}(2m+1) \ge 2\,p(m) - 4\,p_{\ge 2}(m) - m$ for all $m \ge 5$.

## Repository Structure

- `paper/main.pdf` — Compiled 12-page manuscript.
- `paper/main.tex` — LaTeX source (`amsart`).
- `paper/references.bib` — BibTeX bibliography.
- `scripts/verify_all.py` — Standalone exact Python verification suite (brute-force small-$n$ checks, exact `fractions.Fraction` tail certificates, and two independent exact arbitrary-precision $O(N^2)$ dynamic programs up to $n = 5001$).
- `scripts/gen_finite_data.py` — Deterministic generator for `lean/PartitionParity/FiniteData.lean` (balanced 300-leaf `PTree` base-$2^{256}$ Kronecker witnesses for $m < 2400$).
- `lean/` — **Complete pure Lean 4 v4.14.0 formalization** (zero Mathlib, zero `sorry`, zero custom axioms, zero `native_decide`):
  - `PartitionParity/Defs.lean` (663 lines) — Partition definitions, $Q_{od}^{eu,\mathrm{(A)}}$, $Q_{eu}^{od,\mathrm{(A)}}$, `isqrt`, self-contained `List`/`Perm`/`Nodup` infrastructure.
  - `PartitionParity/Conjugate.lean` (376 lines) — Ferrers conjugation `conj`, involutivity, multiplicity identities.
  - `PartitionParity/Transfer.lean` (841 lines) — Monotonicity lemmas and Lemma 2.1 (`q_eu_od_ge_add_p`).
  - `PartitionParity/Prop1.lean` (643 lines) — Proposition 1.4 (`q_eu_od_odd_formula` and lower bound).
  - `PartitionParity/Lemma1.lean` (426 lines) — Lemma 3.1 ($p_{\ge s}(r)$ conjugation injection).
  - `PartitionParity/Lemma2.lean` (768 lines) — Lemma 3.2 (bit-augmented $|\mathcal{V}_J^*(m)|$ injection).
  - `PartitionParity/Lemma3.lean` (822 lines) — Lemma 3.3 ($p_{\ge 2}(r)$ distinct-part-count bound).
  - `PartitionParity/Decomp.lean` (664 lines) — Proposition 4.1 (head-plus-tail split of $Q_{od}^{eu,\mathrm{(A)}}$).
  - `PartitionParity/TailTheorems.lean` (757 lines) — Kernel-checked asymptotic tails (`even_tail` for $m \ge 2000$, `odd_tail` for $m \ge 2400$).
  - `PartitionParity/Kronecker.lean` (1,028 lines) — Base-$2^{256}$ Kronecker polynomial arithmetic, balanced `PTree`, and leaf-by-leaf checkers.
  - `PartitionParity/Pentagonal.lean` (3,373 lines) — Franklin's involution proof of Euler's Pentagonal Number Theorem, pure-$\mathbb{N}$ shifted-Maya / Frobenius hook bound (`q_odd1_sq_le`), and exact $Q_{\mathrm{head}}$ split.
  - `PartitionParity/FiniteData.lean` (6,626 lines) — Generated balanced 300-leaf `PTree` witnesses for $m < 2400$.
  - `PartitionParity/FiniteCheck.lean` (1,114 lines) — Pure-kernel GMP `rfl` / `decide` finite verification for all $m < 2400$ (even and odd).
  - `PartitionParity/Main.lean` (72 lines) — Main theorem assembly (`remark_10_4`, `conjecture_10_3_a`, `remark_10_6_odd`, `complete_classification`).

## Reproducing the Lean 4 Formal Verification

Requires Lean 4 `v4.14.0` (managed automatically by `elan` via `lean/lean-toolchain`):

```bash
cd lean
lake build
```

Verify the exact axiom footprint of all exported theorems:

**Linux / macOS (bash):**
```bash
cd lean
lake env lean --stdin <<'EOF'
import PartitionParity
#print axioms PartitionParity.remark_10_4
#print axioms PartitionParity.conjecture_10_3_a
#print axioms PartitionParity.remark_10_6_odd
#print axioms PartitionParity.complete_classification
#print axioms PartitionParity.q_eu_od_odd_formula
EOF
```

**Windows (PowerShell):**
```powershell
cd lean
@'
import PartitionParity
#print axioms PartitionParity.remark_10_4
#print axioms PartitionParity.conjecture_10_3_a
#print axioms PartitionParity.remark_10_6_odd
#print axioms PartitionParity.complete_classification
#print axioms PartitionParity.q_eu_od_odd_formula
'@ | lake env lean --stdin
```

Verified output (standard Lean 4 axioms only — zero `sorryAx`, zero `Lean.ofReduceBool`):

```text
'PartitionParity.remark_10_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionParity.conjecture_10_3_a' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionParity.remark_10_6_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionParity.complete_classification' depends on axioms: [propext, Classical.choice, Quot.sound]
'PartitionParity.q_eu_od_odd_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Reproducing the Independent Python Verification

```bash
python scripts/verify_all.py
```

## Compiling the Manuscript

```bash
cd paper
pdflatex main.tex
bibtex main
pdflatex main.tex
pdflatex main.tex
```

## Citation & License

Citation metadata is provided in `CITATION.cff`. Code and formalization files are released under the MIT License (`LICENSE`).
