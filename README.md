# PC-000476: Machine-Checked Lean 4 Proof of `cubicCanonicalYangPairBound`

Self-contained Lean 4 (`v4.35.0`) proof of the registered V1 Lean milestone **PC-000476** (`cubicCanonicalYangPairBound`) for Physics Commons problem **PC-476**: a volume-uniform upper bound on the largest eigenvalue of the canonical two-particle density matrix (Yang pair bound) at $\beta |t| \le 1/28$ ($k_B T \ge 28 |t|$) on spinful simple-cubic tori $(\mathbb{Z}/L\mathbb{Z})^3$ ($L \ge 3$) with arbitrary Hermitian site-charge-conserving interactions $V$.

## Theorem proved

In `submission/Solution.lean` (5,892 lines, 339,126 bytes, SHA-256 `2eefed53a55828c7a332ed4f71a08413b7631e75c0892d5718aefc20a6fbc128`), we keep `namespace PC476 ... end PC476` and the theorem signature of `cubicCanonicalYangPairBound` verbatim from `Challenge.lean`, with all helper definitions and lemmas isolated in `namespace PC476Proof`:

```lean
theorem cubicCanonicalYangPairBound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      ∀ (m : ℕ), m ≤ L ^ 3 →
      ∀ (t β : ℝ), 0 < β → β * |t| ≤ (1 : ℝ) / 28 →
      ∀ (V : Matrix (Sector L (2 * m)) (Sector L (2 * m)) ℂ),
        V.IsHermitian → ConservesSiteCharge V →
      ∀ (u : ModePair L → ℂ),
        pairExpectation β (restrictToSector (kinetic t) + V) u ≤
          C * ∑ p : ModePair L, Complex.normSq (u p)
```

We establish this with the explicit uniform constant $C = 10^{13}$, valid for all $L \ge 3$, $0 \le m \le L^3$, $t \in \mathbb{R}$, $\beta > 0$ with $\beta |t| \le 1/28$, all Hermitian $V$ satisfying $[V, Q_x] = 0$ for every site $x$, and all pair vectors $u$.

- **Zero `sorry`**, **zero custom `axiom`**, **zero `native_decide`**, **zero forbidden constructs**.
- Axioms used: only `propext`, `Quot.sound`, `Classical.choice` (checked by `lake comparator` inside `bwrap` with kernel replay from export).

## Relation to earlier submissions

- **Issue #173** ([`OpenRSI-Foundation/physics-commons#173`](https://github.com/OpenRSI-Foundation/physics-commons/issues/173), closed, accepted no-checker `AI-checked` partial result; [`PC-476-update.tex`](https://github.com/ziyu91364-web/physics-commons-pc476/blob/6093aaa73f6913796265f9f893f66bd8bd2a1837/PC-476-update.tex)): This is the **stronger earlier written result** in this same setting. Alongside separate notes on dispersive phonons and transverse stiffness, Sections 1 and 2 of `PC-476-update.tex` bound the full pair density matrix (and any fixed particle order $p$ in the increasing-tuple basis), including the fixed-number canonical trace and arbitrary site-charge-conserving interactions $[V, n_x] = 0$, for $k_B T > 11|t|/\sqrt{2} \approx 7.78|t|$ (from $z = 6$, $d = \sqrt{2}|t|$, and immediate-reversal counting). At $\beta|t| = 1/28$, the Section 1 bound $p! b^p / (1 - \beta J)^p$ with $p = 2$, $b = 2$, and $J = 6\sqrt{2}|t|$ evaluates to $8 / (1 - 6\sqrt{2}/28)^2 \approx 16.47$ (about $16.5$).
- **What this submission adds**: an **independent, machine-checked Lean 4 proof** of the registered V1 Lean milestone `PC-000476` (`cubicCanonicalYangPairBound`) at $k_B T \ge 28|t|$ with $C = 10^{13}$ — **not** a lower temperature threshold (or tighter constant) than accepted issue `#173`.
- **Issue #155** ([`OpenRSI-Foundation/physics-commons#155`](https://github.com/OpenRSI-Foundation/physics-commons/issues/155), closed, withdrawn): referenced in the task specification for the single-site $28.9206|t|$ benchmark. This submission does not depend on `#155`.

## Proof overview

See [`proof.md`](proof.md) for the complete mathematical outline. In brief:

1. **Improved $c = 3$ partition-function ratio bound** (`partition_bound`): For disjoint subsets $X, Y \subset \Lambda$ and bond weights $w_b \in [0, 1]$ vanishing on $\partial X \cup \partial Y$ and equal to $1$ on bonds disjoint from $X \cup Y$, compare $H(w)$ against *both* $A_0 = V + H_K(\Lambda \setminus (X \cup Y))$ and $A_1 = V + H_K(\Lambda \setminus (X \cup Y)) + H_K(X) + H_K(Y)$. Local site/subset parity $(-1)^{Q_x}$ and $(-1)^{Q_X}$ kills the first-order hopping traces at $A_0$ and $A_1$, so Peierls–Bogoliubov yields $Z(A_0) \le Z$ and $Z(A_1) \le Z$. Combining with Weyl's inequality on $\min\bigl(\sum_{b \in E_{\mathrm{int}}} w_b, \sum_{b \in E_{\mathrm{int}}} (1 - w_b)\bigr) \le |E_{\mathrm{int}}|/2 \le \tfrac{3}{2}(|X| + |Y|)$ and $\|h_b\|_{\mathrm{op}} \le 2|t|$ gives
   $$Z(H(w)) \le \exp\bigl(3 \beta |t| (|X| + |Y|)\bigr)\, Z.$$
   Relative to the withdrawn single-site bound in `#155` ($c = 2\sqrt{6} \approx 4.899$, giving $k_B T > 28.9206 |t|$), this improves the exponential factor to $c = 3$, strictly clearing the registered $28 |t|$ cutoff (though not the stronger earlier written threshold $11|t|/\sqrt{2} \approx 7.78|t|$ of `#173`): at $\beta |t| \le 1/28$,
   $$\alpha = 2\beta|t| e^{3\beta|t|} \le \frac{1}{14} e^{3/28} < \frac{50}{51} \cdot \frac{256}{3125}.$$
2. **Generalized Schatten–Hölder inequality** (`norm_trace_expChain_le`): Proved from scratch via Hadamard's three-lines theorem (`hadamard_three_lines`) on complexified imaginary-time chains for a single Hermitian matrix.
3. **Duhamel formula and stopping-tree cluster expansion** (`expand_cluster`, `stopSum_nil_le_treeSum`): Using exact Brydges–Kennedy-style stopping weights (`sum_seqWeight_eq_one`), any pair expectation $\Gamma_{pq} = \operatorname{Tr}(c_{p_1}^\dagger c_{p_2}^\dagger c_{q_2} c_{q_1} e^{-\beta H})/Z$ is expanded in at most two clusters (with site-charge conservation killing every unstopped boundary-free cluster), bounding each tree $T$ by $(2\beta|t|)^{|T|} \cdot e^{3\beta|t||V(T)|}$.
4. **Elementary tree counting and Schur test** (`sum_RTree_edges_le`, `encodeR_spec`, `row_sum_pair_bound`): Every tree extension on the cubic torus injects into a 6-rooted 5-ary depth-bounded tree (`RTree n`), whose generating function obeys $r_{n+1} = (1 + x r_n)^5 \le 3125/1024$ for $0 \le x \le 256/3125$. Absorbing vertex-count factors $(|T|+1)^2 \le 10^5 (51/50)^{|T|}$ gives a uniform Schur row sum $\sum_q |\Gamma_{pq}| \le 10^{13}$, and Hermiticity + AM-GM conclude the proof.

## Repository contents

- `submission/Solution.lean` — complete self-contained Lean 4 proof (v4.35.0)
- `check_output.txt` — exact output of the official local V1 Lean verifier (`lake comparator` in `bwrap`)
- `proof.md` — concise mathematical exposition mapping each step to Lean declarations
- `log.md` — concise development log (timestamps, iterations, key fixes)
- `verify.sh` — reproduction script invoking the official verifier
- `README.md` — this file

## Verification

See [`check_output.txt`](check_output.txt) for the exact JSON verdict line printed by the official verifier (`lake comparator` inside `bwrap` with kernel replay).
